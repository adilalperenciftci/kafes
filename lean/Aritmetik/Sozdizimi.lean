import Lean

namespace Kafes.Aritmetik

mutual
inductive PRCode where
  | zero (arity : Nat)
  | successor
  | projection (arity index : Nat)
  | composition (outer : PRCode) (inners : PRArgs) (arity : Nat)
  | recursion (base step : PRCode) (arity : Nat)

inductive PRArgs where
  | nil
  | cons (head : PRCode) (tail : PRArgs)
end

deriving instance Repr, DecidableEq for PRCode, PRArgs

def PRArgs.length : PRArgs → Nat
  | .nil => 0
  | .cons _ tail => tail.length + 1

def PRCode.arity : PRCode → Nat
  | .zero arity => arity
  | .successor => 1
  | .projection arity _ => arity
  | .composition _ _ arity => arity
  | .recursion _ _ arity => arity + 1

mutual
def PRCode.WellFormed : PRCode → Prop
  | .zero _ => True
  | .successor => True
  | .projection arity index => index < arity
  | .composition outer inners arity =>
      outer.WellFormed ∧ inners.length = outer.arity ∧ inners.WellFormed arity
  | .recursion base step arity =>
      base.WellFormed ∧ step.WellFormed ∧
        base.arity = arity ∧ step.arity = arity + 2

def PRArgs.WellFormed (arity : Nat) : PRArgs → Prop
  | .nil => True
  | .cons head tail =>
      head.WellFormed ∧ head.arity = arity ∧ tail.WellFormed arity
end

mutual
def PRCode.eval : PRCode → List Nat → Nat
  | .zero _, _ => 0
  | .successor, arguments => (arguments.head?.getD 0) + 1
  | .projection _ index, arguments => (arguments[index]?.getD 0)
  | .composition outer inners _, arguments =>
      outer.eval (inners.eval arguments)
  | .recursion base step _, arguments =>
      (arguments.head?.getD 0).rec (base.eval arguments.tail)
        (fun index previous => step.eval (index :: previous :: arguments.tail))

def PRArgs.eval : PRArgs → List Nat → List Nat
  | .nil, _ => []
  | .cons head tail, arguments => head.eval arguments :: tail.eval arguments
end

mutual
inductive Term where
  | bound (index : Nat)
  | zero
  | successor (term : Term)
  | add (first second : Term)
  | multiply (first second : Term)
  | call (function : PRCode) (arguments : TermArgs)

inductive TermArgs where
  | nil
  | cons (head : Term) (tail : TermArgs)
end

deriving instance Repr, DecidableEq for Term, TermArgs

def numeral : Nat → Term
  | 0 => .zero
  | n + 1 => .successor (numeral n)

inductive Formula where
  | equal (first second : Term)
  | bottom
  | implies (premise conclusion : Formula)
  | universal (body : Formula)
  deriving Repr, DecidableEq

def Formula.negate (formula : Formula) : Formula :=
  .implies formula .bottom

def Formula.exists (body : Formula) : Formula :=
  (Formula.universal body.negate).negate

def Formula.conjoin (first second : Formula) : Formula :=
  Formula.negate (Formula.implies first (Formula.implies second .bottom))

mutual
def Term.value (environment : Nat → Nat) : Term → Nat
  | .bound index => environment index
  | .zero => 0
  | .successor term => term.value environment + 1
  | .add first second => first.value environment + second.value environment
  | .multiply first second => first.value environment * second.value environment
  | .call function arguments =>
      function.eval (arguments.value environment)

def TermArgs.value (environment : Nat → Nat) : TermArgs → List Nat
  | .nil => []
  | .cons head tail => head.value environment :: tail.value environment
end

mutual
def Term.substitute (replacement : Nat → Term) : Term → Term
  | .bound index => replacement index
  | .zero => .zero
  | .successor term => .successor (term.substitute replacement)
  | .add first second =>
      .add (first.substitute replacement) (second.substitute replacement)
  | .multiply first second =>
      .multiply (first.substitute replacement) (second.substitute replacement)
  | .call function arguments => .call function (arguments.substitute replacement)

def TermArgs.substitute (replacement : Nat → Term) : TermArgs → TermArgs
  | .nil => .nil
  | .cons head tail =>
      .cons (head.substitute replacement) (tail.substitute replacement)
end

def Term.shift (term : Term) : Term :=
  term.substitute (fun index => .bound (index + 1))

def underBinder (replacement : Nat → Term) : Nat → Term
  | 0 => .bound 0
  | index + 1 => (replacement index).shift

def Formula.substitute (replacement : Nat → Term) : Formula → Formula
  | .equal first second =>
      .equal (first.substitute replacement) (second.substitute replacement)
  | .bottom => .bottom
  | .implies first second =>
      .implies (first.substitute replacement) (second.substitute replacement)
  | .universal body => .universal (body.substitute (underBinder replacement))

def atZero (replacement : Term) : Nat → Term
  | 0 => replacement
  | index + 1 => .bound index

def Formula.instantiate (body : Formula) (replacement : Term) : Formula :=
  body.substitute (atZero replacement)

def bind (environment : Nat → Nat) (value : Nat) : Nat → Nat
  | 0 => value
  | index + 1 => environment index

def Formula.TrueIn (environment : Nat → Nat) : Formula → Prop
  | .equal first second => first.value environment = second.value environment
  | .bottom => False
  | .implies premise conclusion =>
      premise.TrueIn environment → conclusion.TrueIn environment
  | .universal body => ∀ value : Nat, body.TrueIn (bind environment value)

def Formula.TrueInStandard (formula : Formula) : Prop :=
  ∀ environment, formula.TrueIn environment

mutual
theorem Term.value_substitute (term : Term) (replacement : Nat → Term)
    (environment : Nat → Nat) :
    (term.substitute replacement).value environment =
      term.value (fun index => (replacement index).value environment) := by
  cases term with
  | bound index => rfl
  | zero => rfl
  | successor term =>
      simp only [Term.substitute, Term.value, Term.value_substitute]
  | add first second =>
      simp only [Term.substitute, Term.value, Term.value_substitute]
  | multiply first second =>
      simp only [Term.substitute, Term.value, Term.value_substitute]
  | call function arguments =>
      simp only [Term.substitute, Term.value, TermArgs.value_substitute]

theorem TermArgs.value_substitute (arguments : TermArgs) (replacement : Nat → Term)
    (environment : Nat → Nat) :
    (arguments.substitute replacement).value environment =
      arguments.value (fun index => (replacement index).value environment) := by
  cases arguments with
  | nil => rfl
  | cons head tail =>
      simp only [TermArgs.substitute, TermArgs.value,
        Term.value_substitute, TermArgs.value_substitute]
end

theorem Term.value_shift (term : Term) (environment : Nat → Nat) (value : Nat) :
    term.shift.value (bind environment value) = term.value environment := by
  rw [Term.shift, Term.value_substitute]
  rfl

theorem underBinder_value (replacement : Nat → Term)
    (environment : Nat → Nat) (value : Nat) :
    (fun index => (underBinder replacement index).value (bind environment value)) =
      bind (fun index => (replacement index).value environment) value := by
  funext index
  cases index with
  | zero => rfl
  | succ index =>
      simp only [underBinder, Term.value_shift, bind]

theorem Formula.trueIn_substitute (formula : Formula) (replacement : Nat → Term)
    (environment : Nat → Nat) :
    (formula.substitute replacement).TrueIn environment ↔
      formula.TrueIn (fun index => (replacement index).value environment) := by
  induction formula generalizing replacement environment with
  | equal first second =>
      simp only [Formula.substitute, Formula.TrueIn, Term.value_substitute]
  | bottom => rfl
  | implies first second firstInduction secondInduction =>
      simp only [Formula.substitute, Formula.TrueIn, firstInduction, secondInduction]
  | universal body inductionHypothesis =>
      simp only [Formula.substitute, Formula.TrueIn, inductionHypothesis]
      constructor
      · intro hypothesis value
        simpa only [underBinder_value] using hypothesis value
      · intro hypothesis value
        simpa only [underBinder_value] using hypothesis value

theorem Formula.trueIn_instantiate (body : Formula) (replacement : Term)
    (environment : Nat → Nat) :
    (body.instantiate replacement).TrueIn environment ↔
      body.TrueIn (bind environment (replacement.value environment)) := by
  rw [Formula.instantiate, Formula.trueIn_substitute]
  have same : (fun index => (atZero replacement index).value environment) =
      bind environment (replacement.value environment) := by
    funext index
    cases index <;> rfl
  rw [same]

end Kafes.Aritmetik
