import Aritmetik.Kodlama
import Aritmetik.Numeral

namespace Kafes.Aritmetik

mutual
theorem Term.substitute_twice (term : Term) (first second : Nat → Term) :
    (term.substitute first).substitute second =
      term.substitute (fun index => (first index).substitute second) := by
  cases term with
  | bound index => rfl
  | zero => rfl
  | successor term =>
      simp only [Term.substitute, Term.substitute_twice]
  | add left right =>
      simp only [Term.substitute, Term.substitute_twice]
  | multiply left right =>
      simp only [Term.substitute, Term.substitute_twice]
  | call function arguments =>
      simp only [Term.substitute, TermArgs.substitute_twice]

theorem TermArgs.substitute_twice (arguments : TermArgs)
    (first second : Nat → Term) :
    (arguments.substitute first).substitute second =
      arguments.substitute (fun index => (first index).substitute second) := by
  cases arguments with
  | nil => rfl
  | cons head tail =>
      simp only [TermArgs.substitute, Term.substitute_twice,
        TermArgs.substitute_twice]
end

theorem Term.shift_substitute (term : Term) (replacement : Nat → Term) :
    term.shift.substitute (underBinder replacement) =
      (term.substitute replacement).shift := by
  simp only [Term.shift, Term.substitute_twice]
  rfl

mutual
theorem Term.substitute_identity (term : Term) :
    term.substitute (fun index => .bound index) = term := by
  cases term with
  | bound index => rfl
  | zero => rfl
  | successor term =>
      simp only [Term.substitute, Term.substitute_identity]
  | add first second =>
      simp only [Term.substitute, Term.substitute_identity]
  | multiply first second =>
      simp only [Term.substitute, Term.substitute_identity]
  | call function arguments =>
      simp only [Term.substitute, TermArgs.substitute_identity]

theorem TermArgs.substitute_identity (arguments : TermArgs) :
    arguments.substitute (fun index => .bound index) = arguments := by
  cases arguments with
  | nil => rfl
  | cons head tail =>
      simp only [TermArgs.substitute, Term.substitute_identity,
        TermArgs.substitute_identity]
end

theorem Formula.substitute_identity (formula : Formula) :
    formula.substitute (fun index => .bound index) = formula := by
  induction formula with
  | equal first second =>
      simp only [Formula.substitute, Term.substitute_identity]
  | bottom => rfl
  | implies first second firstHypothesis secondHypothesis =>
      simp only [Formula.substitute, firstHypothesis, secondHypothesis]
  | universal body hypothesis =>
      have same : underBinder (fun index => Term.bound index) =
          fun index => Term.bound index := by
        funext index
        cases index <;> rfl
      simp only [Formula.substitute, same, hypothesis]

theorem Formula.substitute_twice (formula : Formula)
    (first second : Nat → Term) :
    (formula.substitute first).substitute second =
      formula.substitute (fun index => (first index).substitute second) := by
  induction formula generalizing first second with
  | equal left right =>
      simp only [Formula.substitute, Term.substitute_twice]
  | bottom => rfl
  | implies left right leftHypothesis rightHypothesis =>
      simp only [Formula.substitute, leftHypothesis, rightHypothesis]
  | universal body inductionHypothesis =>
      simp only [Formula.substitute]
      rw [inductionHypothesis]
      have same :
          (fun index => (underBinder first index).substitute (underBinder second)) =
            underBinder (fun index => (first index).substitute second) := by
        funext index
        cases index with
        | zero => rfl
        | succ index => exact Term.shift_substitute (first index) second
      rw [same]

def Formula.shift (formula : Formula) : Formula :=
  formula.substitute (fun index => .bound (index + 1))

theorem Formula.shift_instantiate (formula : Formula) (replacement : Term) :
    formula.shift.instantiate replacement = formula := by
  simp only [Formula.shift, Formula.instantiate, Formula.substitute_twice]
  have same : (fun index => (Term.bound (index + 1)).substitute
        (atZero replacement)) = fun index => Term.bound index := by
    funext index
    rfl
  rw [same]
  exact Formula.substitute_identity formula

theorem Term.shift_instantiate (term replacement : Term) :
    term.shift.substitute (atZero replacement) = term := by
  simp only [Term.shift, Term.substitute_twice]
  have same : (fun index => (Term.bound (index + 1)).substitute
        (atZero replacement)) = fun index => Term.bound index := by
    funext index
    rfl
  rw [same]
  exact Term.substitute_identity term

def Formula.OneParameter (formula : Formula) : Prop :=
  ∀ first second : Nat → Term,
    first 0 = second 0 → formula.substitute first = formula.substitute second

theorem oneParameter_numeral_equality (number : Nat) :
    (Formula.equal (.bound 0) (compactNumeral number)).OneParameter := by
  intro first second same
  simp only [Formula.substitute, Term.substitute, compactNumeral_substitute]
  exact congrArg (fun term => Formula.equal term (compactNumeral number)) same

def substitutedCode (number : Nat) : Nat :=
  match Formula.decode number with
  | none => 0
  | some formula => (formula.instantiate (compactNumeral number)).code

theorem substitutedCode_of_code (formula : Formula) :
    substitutedCode formula.code =
      (formula.instantiate (compactNumeral formula.code)).code := by
  simp only [substitutedCode, Formula.decode_code]

def diagonalTemplate (function : PRCode) (body : Formula) : Formula :=
  body.instantiate (.call function (.cons (.bound 0) .nil))

def fixedPoint (function : PRCode) (body : Formula) : Formula :=
  (diagonalTemplate function body).instantiate
    (compactNumeral (diagonalTemplate function body).code)

theorem fixedPoint_shape (function : PRCode) (body : Formula)
    (onlyParameter : body.OneParameter) :
    fixedPoint function body =
      body.instantiate (.call function
        (.cons (compactNumeral (diagonalTemplate function body).code) .nil)) := by
  unfold fixedPoint diagonalTemplate Formula.instantiate
  rw [Formula.substitute_twice]
  apply onlyParameter
  rfl

theorem substitutedCode_template (function : PRCode) (body : Formula) :
    substitutedCode (diagonalTemplate function body).code =
      (fixedPoint function body).code := by
  exact substitutedCode_of_code (diagonalTemplate function body)

theorem diagonalTerm_value (function : PRCode) (body : Formula)
    (represents : ∀ number, function.eval [number] = substitutedCode number)
    (environment : Nat → Nat) :
    (Term.call function (.cons
      (compactNumeral (diagonalTemplate function body).code) .nil)).value environment =
      (fixedPoint function body).code := by
  simp only [Term.value, TermArgs.value, compactNumeral_value, represents,
    substitutedCode_template]

#print axioms Formula.substitute_twice
#print axioms Formula.shift_instantiate
#print axioms oneParameter_numeral_equality
#print axioms fixedPoint_shape
#print axioms diagonalTerm_value

end Kafes.Aritmetik
