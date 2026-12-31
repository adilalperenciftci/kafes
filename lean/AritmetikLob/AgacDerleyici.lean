import AritmetikLob.AgacTablo

namespace Kafes.Aritmetik

mutual
inductive LobExpr where
  | zero
  | project (index : Nat)
  | successor (inner : LobExpr)
  | call (function : PRCode) (arguments : LobExprArgs)

inductive LobExprArgs where
  | nil
  | cons (head : LobExpr) (tail : LobExprArgs)
end

def LobExprArgs.length : LobExprArgs → Nat
  | .nil => 0
  | .cons _ tail => tail.length + 1

mutual
def LobExpr.WellFormed (arity : Nat) : LobExpr → Prop
  | .zero => True
  | .project index => index < arity
  | .successor inner => inner.WellFormed arity
  | .call function arguments =>
      function.WellFormed ∧ arguments.length = function.arity ∧
        arguments.WellFormed arity

def LobExprArgs.WellFormed (arity : Nat) : LobExprArgs → Prop
  | .nil => True
  | .cons head tail => head.WellFormed arity ∧ tail.WellFormed arity
end

mutual
def LobExpr.code (arity : Nat) : LobExpr → PRCode
  | .zero => .zero arity
  | .project index => .projection arity index
  | .successor inner =>
      .composition .successor (.cons (inner.code arity) .nil) arity
  | .call function arguments =>
      .composition function (arguments.codes arity) arity

def LobExprArgs.codes (arity : Nat) : LobExprArgs → PRArgs
  | .nil => .nil
  | .cons head tail => .cons (head.code arity) (tail.codes arity)
end

theorem LobExpr.code_arity (expression : LobExpr) (arity : Nat) :
    (expression.code arity).arity = arity := by
  cases expression <;> rfl

theorem LobExprArgs.codes_length (arguments : LobExprArgs) (arity : Nat) :
    (arguments.codes arity).length = arguments.length := by
  cases arguments with
  | nil => rfl
  | cons head tail =>
      simpa [LobExprArgs.codes, PRArgs.length, LobExprArgs.length] using
        LobExprArgs.codes_length tail arity

mutual
theorem LobExpr.code_wellFormed (expression : LobExpr) (arity : Nat)
    (given : expression.WellFormed arity) :
    (expression.code arity).WellFormed := by
  cases expression with
  | zero => trivial
  | project index => exact given
  | successor inner =>
      have innerWF := inner.code_wellFormed arity given
      change True ∧ 1 = 1 ∧
        ((inner.code arity).WellFormed ∧
          (inner.code arity).arity = arity ∧ True)
      exact ⟨trivial, rfl, innerWF, inner.code_arity arity, trivial⟩
  | call function arguments =>
      obtain ⟨functionWF, lengthEq, argsWF⟩ := given
      have compiled := arguments.codes_wellFormed arity argsWF
      change function.WellFormed ∧
        (arguments.codes arity).length = function.arity ∧
          (arguments.codes arity).WellFormed arity
      exact ⟨functionWF, by rw [arguments.codes_length, lengthEq], compiled⟩

theorem LobExprArgs.codes_wellFormed (arguments : LobExprArgs)
    (arity : Nat) (given : arguments.WellFormed arity) :
    (arguments.codes arity).WellFormed arity := by
  cases arguments with
  | nil => trivial
  | cons head tail =>
      obtain ⟨headWF, tailWF⟩ := given
      have compiledHead := head.code_wellFormed arity headWF
      have compiledTail := tail.codes_wellFormed arity tailWF
      change (head.code arity).WellFormed ∧
        (head.code arity).arity = arity ∧
          (tail.codes arity).WellFormed arity
      exact ⟨compiledHead, head.code_arity arity, compiledTail⟩
end

mutual
def LobExpr.term (inputs : TermArgs) : LobExpr → Term
  | .zero => .zero
  | .project index => inputs.get index
  | .successor inner => .successor (inner.term inputs)
  | .call function arguments =>
      .call function (TermArgs.fromList (arguments.terms inputs))

def LobExprArgs.terms (inputs : TermArgs) : LobExprArgs → List Term
  | .nil => []
  | .cons head tail => head.term inputs :: tail.terms inputs
end

mutual
def LobExpr.value (inputs : List Nat) : LobExpr → Nat
  | .zero => 0
  | .project index => (inputs[index]?.getD 0)
  | .successor inner => inner.value inputs + 1
  | .call function arguments => function.eval (arguments.values inputs)

def LobExprArgs.values (inputs : List Nat) : LobExprArgs → List Nat
  | .nil => []
  | .cons head tail => head.value inputs :: tail.values inputs
end

mutual
theorem LobExpr.code_eval (expression : LobExpr)
    (arity : Nat) (inputs : List Nat) :
    (expression.code arity).eval inputs = expression.value inputs := by
  cases expression with
  | zero => rfl
  | project index => rfl
  | successor inner =>
      simpa [LobExpr.code, PRCode.eval, PRArgs.eval, LobExpr.value,
        LobExprArgs.values] using
        inner.code_eval arity inputs
  | call function arguments =>
      simpa [LobExpr.code, PRCode.eval, LobExpr.value] using
        congrArg function.eval (arguments.codes_eval arity inputs)

theorem LobExprArgs.codes_eval (arguments : LobExprArgs)
    (arity : Nat) (inputs : List Nat) :
    (arguments.codes arity).eval inputs = arguments.values inputs := by
  cases arguments with
  | nil => rfl
  | cons head tail =>
      simp [LobExprArgs.codes, PRArgs.eval, LobExprArgs.values,
        head.code_eval arity inputs, tail.codes_eval arity inputs]
end

mutual
theorem LobExpr.provable_code (expression : LobExpr)
    (arity : Nat) (inputs : TermArgs) :
    Provable (.equal (.call (expression.code arity) inputs)
      (expression.term inputs)) := by
  cases expression with
  | zero =>
      exact provable_axiom (.primitiveZero arity inputs)
  | project index =>
      exact provable_axiom (.primitiveProjection arity index inputs)
  | successor inner =>
      let intermediate : Term := .call (inner.code arity) inputs
      have composition : Provable (.equal
          (.call ((LobExpr.successor inner).code arity) inputs)
          (.call .successor (.cons intermediate .nil))) := by
        simpa [LobExpr.code, AxiomCode.formula, PRArgs.composed,
          intermediate] using
          (provable_axiom (.primitiveComposition .successor
            (.cons (inner.code arity) .nil) arity inputs))
      have primitive : Provable (.equal
          (.call .successor (.cons intermediate .nil))
          (.successor intermediate)) :=
        provable_axiom (.primitiveSuccessor (.cons intermediate .nil))
      exact provable_eq_trans (provable_eq_trans composition primitive)
        (provable_eq_successor (inner.provable_code arity inputs))
  | call function arguments =>
      have composition : Provable (.equal
          (.call ((LobExpr.call function arguments).code arity) inputs)
          (.call function ((arguments.codes arity).composed inputs))) := by
        simpa [LobExpr.code, AxiomCode.formula] using
          (provable_axiom (.primitiveComposition function
            (arguments.codes arity) arity inputs))
      have converted : Provable (.equal
          (.call function ((arguments.codes arity).composed inputs))
          (.call function (TermArgs.fromList (arguments.terms inputs)))) := by
        simpa [PRArgs.fromList_calls] using
          (provable_call_congr function
            (arguments.provable_terms arity inputs) [])
      exact provable_eq_trans composition converted

theorem LobExprArgs.provable_terms (arguments : LobExprArgs)
    (arity : Nat) (inputs : TermArgs) :
    TermwiseProvableEq ((arguments.codes arity).calls inputs)
      (arguments.terms inputs) := by
  cases arguments with
  | nil => exact .nil
  | cons head tail =>
      exact .cons (head.provable_code arity inputs)
        (tail.provable_terms arity inputs)
end

end Kafes.Aritmetik
