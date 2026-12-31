import Aritmetik.PRToplama

namespace Kafes.Aritmetik

def TermArgs.fromList : List Term → TermArgs
  | [] => .nil
  | term :: rest => .cons term (TermArgs.fromList rest)

def TermArgs.numerals (values : List Nat) : TermArgs :=
  TermArgs.fromList (values.map numeral)

theorem TermArgs.numerals_first (values : List Nat) :
    (TermArgs.numerals values).first = numeral (values.head?.getD 0) := by
  cases values <;> rfl

theorem TermArgs.numerals_get (values : List Nat) (index : Nat) :
    (TermArgs.numerals values).get index =
      numeral (values[index]?.getD 0) := by
  induction index generalizing values with
  | zero => cases values <;> rfl
  | succ index hypothesis =>
      cases values with
      | nil => rfl
      | cons head rest => exact hypothesis rest

theorem PRArgs.eval_length (inners : PRArgs) (values : List Nat) :
    (inners.eval values).length = inners.length := by
  cases inners with
  | nil => rfl
  | cons head rest =>
      simp only [PRArgs.eval, List.length_cons, PRArgs.length,
        PRArgs.eval_length rest values]
termination_by sizeOf inners

def PRArgs.calls : PRArgs → TermArgs → List Term
  | .nil, _ => []
  | .cons head rest, arguments =>
      .call head arguments :: rest.calls arguments

theorem PRArgs.fromList_calls (inners : PRArgs) (arguments : TermArgs) :
    TermArgs.fromList (inners.calls arguments) =
      inners.composed arguments := by
  cases inners with
  | nil => rfl
  | cons head rest =>
      simp [PRArgs.calls, TermArgs.fromList, PRArgs.composed,
        PRArgs.fromList_calls rest arguments]
termination_by sizeOf inners

theorem TermArgs.fromList_substitute (terms : List Term)
    (replacement : Nat → Term) :
    (TermArgs.fromList terms).substitute replacement =
      TermArgs.fromList (terms.map (·.substitute replacement)) := by
  induction terms with
  | nil => rfl
  | cons term rest hypothesis =>
      simp [TermArgs.fromList, TermArgs.substitute, hypothesis]

theorem provable_eq_context (context first second : Term)
    (given : Provable (.equal first second)) :
    Provable (.equal (context.substitute (atZero first))
      (context.substitute (atZero second))) := by
  let before := context.substitute (atZero first)
  let template : Formula := .equal before.shift context
  have instantiatedFirst : template.instantiate first =
      .equal before before := by
    simp [template, before, Formula.instantiate, Formula.substitute,
      Term.shift_instantiate]
  have instantiatedSecond : template.instantiate second =
      .equal before (context.substitute (atZero second)) := by
    simp [template, Formula.instantiate, Formula.substitute,
      Term.shift_instantiate]
  have substitution : Provable (.implies (.equal first second)
      (.implies (.equal before before)
        (.equal before (context.substitute (atZero second))))) := by
    simpa only [AxiomCode.formula, instantiatedFirst, instantiatedSecond] using
      (provable_axiom (.equalitySubstitution template first second))
  exact provable_mp (provable_mp substitution given)
    (provable_axiom (.equalityReflexive before))

theorem provable_call_replace (function : PRCode) (leading suffix : List Term)
    {first second : Term} (given : Provable (.equal first second)) :
    Provable (.equal
      (.call function (TermArgs.fromList (leading ++ first :: suffix)))
      (.call function (TermArgs.fromList (leading ++ second :: suffix)))) := by
  let context : Term := .call function (TermArgs.fromList
    ((leading.map Term.shift) ++ .bound 0 :: (suffix.map Term.shift)))
  have instantiateContext (value : Term) :
      context.substitute (atZero value) =
        .call function (TermArgs.fromList (leading ++ value :: suffix)) := by
    simp [context, Term.substitute, TermArgs.fromList_substitute,
      List.map_append, List.map_map, Function.comp_def,
      Term.shift_instantiate, atZero]
  simpa only [instantiateContext] using
    (provable_eq_context context first second given)

inductive TermwiseProvableEq : List Term → List Term → Prop where
  | nil : TermwiseProvableEq [] []
  | cons {left right : Term} {leftRest rightRest : List Term}
      (head : Provable (.equal left right))
      (tail : TermwiseProvableEq leftRest rightRest) :
      TermwiseProvableEq (left :: leftRest) (right :: rightRest)

theorem TermwiseProvableEq.reflexive (terms : List Term) :
    TermwiseProvableEq terms terms := by
  induction terms with
  | nil => exact .nil
  | cons term rest hypothesis =>
      exact .cons (provable_axiom (.equalityReflexive term)) hypothesis

theorem provable_call_congr (function : PRCode) {first second : List Term}
    (related : TermwiseProvableEq first second) (leading : List Term) :
    Provable (.equal
      (.call function (TermArgs.fromList (leading ++ first)))
      (.call function (TermArgs.fromList (leading ++ second)))) := by
  induction related generalizing leading with
  | nil => exact provable_axiom (.equalityReflexive _)
  | @cons left right firstRest secondRest head tail hypothesis =>
      have firstStep : Provable (.equal
          (.call function (TermArgs.fromList (leading ++ left :: firstRest)))
          (.call function (TermArgs.fromList (leading ++ right :: firstRest)))) :=
        provable_call_replace function leading firstRest head
      have lastStep : Provable (.equal
          (.call function (TermArgs.fromList (leading ++ right :: firstRest)))
          (.call function (TermArgs.fromList (leading ++ right :: secondRest)))) := by
        simpa [List.append_assoc] using hypothesis (leading ++ [right])
      exact provable_eq_trans firstStep lastStep

mutual
theorem PRCode.provable_numeric (function : PRCode)
    (wellFormed : function.WellFormed) (values : List Nat)
    (correctLength : values.length = function.arity) :
    Provable (.equal (.call function (TermArgs.numerals values))
      (numeral (function.eval values))) := by
  cases function with
  | zero arity =>
      exact provable_axiom (.primitiveZero arity (TermArgs.numerals values))
  | successor =>
      simpa only [AxiomCode.formula, TermArgs.numerals_first,
        PRCode.eval, numeral] using
        (provable_axiom (.primitiveSuccessor (TermArgs.numerals values)))
  | projection arity index =>
      simpa only [AxiomCode.formula, TermArgs.numerals_get, PRCode.eval] using
        (provable_axiom
          (.primitiveProjection arity index (TermArgs.numerals values)))
  | composition outer inners arity =>
      obtain ⟨outerWellFormed, innerLength, innersWellFormed⟩ := wellFormed
      have arguments : TermwiseProvableEq
          (inners.calls (TermArgs.numerals values))
          ((inners.eval values).map numeral) :=
        PRArgs.provable_numeric inners arity innersWellFormed values correctLength
      have composition : Provable (.equal
          (.call (.composition outer inners arity) (TermArgs.numerals values))
          (.call outer (inners.composed (TermArgs.numerals values)))) :=
        provable_axiom (.primitiveComposition outer inners arity
          (TermArgs.numerals values))
      have congruence : Provable (.equal
          (.call outer (inners.composed (TermArgs.numerals values)))
          (.call outer (TermArgs.numerals (inners.eval values)))) := by
        simpa only [List.nil_append, PRArgs.fromList_calls, TermArgs.numerals] using
          (provable_call_congr outer arguments [])
      have outgoing : Provable (.equal
          (.call outer (TermArgs.numerals (inners.eval values)))
          (numeral (outer.eval (inners.eval values)))) :=
        PRCode.provable_numeric outer outerWellFormed (inners.eval values)
          (by rw [PRArgs.eval_length, innerLength])
      exact provable_eq_trans (provable_eq_trans composition congruence) outgoing
  | recursion base step arity =>
      obtain ⟨baseWellFormed, stepWellFormed, baseArity, stepArity⟩ := wellFormed
      cases values with
      | nil => simp [PRCode.arity] at correctLength
      | cons counter parameters =>
          have parametersLength : parameters.length = arity := by
            simp only [List.length_cons, PRCode.arity] at correctLength
            omega
          have recursor (index : Nat) : Provable (.equal
              (.call (.recursion base step arity)
                (.cons (numeral index) (TermArgs.numerals parameters)))
              (numeral ((PRCode.recursion base step arity).eval
                (index :: parameters)))) := by
            induction index with
            | zero =>
                have recurrence : Provable (.equal
                    (.call (.recursion base step arity)
                      (.cons .zero (TermArgs.numerals parameters)))
                    (.call base (TermArgs.numerals parameters))) :=
                  provable_axiom (.primitiveRecursionZero base step arity
                    (TermArgs.numerals parameters))
                have initial : Provable (.equal
                    (.call base (TermArgs.numerals parameters))
                    (numeral (base.eval parameters))) :=
                  PRCode.provable_numeric base baseWellFormed parameters
                    (parametersLength.trans baseArity.symm)
                exact provable_eq_trans recurrence initial
            | succ index hypothesis =>
                let previous : Nat :=
                  (PRCode.recursion base step arity).eval (index :: parameters)
                let previousTerm : Term :=
                  .call (.recursion base step arity)
                    (.cons (numeral index) (TermArgs.numerals parameters))
                let stepTerms : List Term :=
                  numeral index :: previousTerm :: parameters.map numeral
                have recurrence : Provable (.equal
                    (.call (.recursion base step arity)
                      (.cons (numeral (index + 1)) (TermArgs.numerals parameters)))
                    (.call step (TermArgs.fromList stepTerms))) :=
                  provable_axiom (.primitiveRecursionSuccessor base step arity
                    (numeral index) (TermArgs.numerals parameters))
                have related : TermwiseProvableEq stepTerms
                    ((index :: previous :: parameters).map numeral) :=
                  .cons (provable_axiom (.equalityReflexive (numeral index)))
                    (.cons hypothesis
                      (TermwiseProvableEq.reflexive (parameters.map numeral)))
                have congruence : Provable (.equal
                    (.call step (TermArgs.fromList stepTerms))
                    (.call step (TermArgs.numerals
                      (index :: previous :: parameters)))) := by
                  simpa only [List.nil_append, TermArgs.numerals] using
                    (provable_call_congr step related [])
                have calculated : Provable (.equal
                    (.call step (TermArgs.numerals
                      (index :: previous :: parameters)))
                    (numeral (step.eval
                      (index :: previous :: parameters)))) :=
                  PRCode.provable_numeric step stepWellFormed
                    (index :: previous :: parameters) (by simp [stepArity, parametersLength])
                exact provable_eq_trans
                  (provable_eq_trans recurrence congruence) calculated
          exact recursor counter

theorem PRArgs.provable_numeric (inners : PRArgs) (arity : Nat)
    (wellFormed : inners.WellFormed arity) (values : List Nat)
    (correctLength : values.length = arity) :
    TermwiseProvableEq (inners.calls (TermArgs.numerals values))
      ((inners.eval values).map numeral) := by
  cases inners with
  | nil => exact .nil
  | cons head rest =>
      obtain ⟨headWellFormed, headArity, restWellFormed⟩ := wellFormed
      exact .cons
        (PRCode.provable_numeric head headWellFormed values
          (correctLength.trans headArity.symm))
        (PRArgs.provable_numeric rest arity restWellFormed values correctLength)
end

theorem multiplication_numerals (first second : Nat) :
    Provable (.equal (.multiply (numeral first) (numeral second))
      (numeral (first * second))) := by
  induction second with
  | zero =>
      exact provable_axiom (.multiplicationZero (numeral first))
  | succ second hypothesis =>
      have recursive : Provable (.equal
          (.multiply (numeral first) (.successor (numeral second)))
          (.add (.multiply (numeral first) (numeral second)) (numeral first))) :=
        provable_axiom (.multiplicationSuccessor (numeral first) (numeral second))
      have substituted : Provable (.equal
          (.add (.multiply (numeral first) (numeral second)) (numeral first))
          (.add (numeral (first * second)) (numeral first))) := by
        simpa only [Term.substitute, atZero, numeral_substitute] using
          (provable_eq_context (.add (.bound 0) (numeral first))
            (.multiply (numeral first) (numeral second))
            (numeral (first * second)) hypothesis)
      have summed := addition_numerals (first * second) first
      have result := provable_eq_trans (provable_eq_trans recursive substituted) summed
      simpa only [← Nat.succ_eq_add_one, numeral, Nat.mul_succ] using result

theorem compactNumeral_provable (number : Nat) :
    Provable (.equal (compactNumeral number) (numeral number)) := by
  induction number using Nat.strongRecOn with
  | ind number hypothesis =>
      by_cases zero : number = 0
      · subst number
        simpa [compactNumeral, numeral, AxiomCode.formula] using
          (provable_axiom (.equalityReflexive .zero))
      by_cases one : number = 1
      · subst number
        simpa [compactNumeral, numeral, AxiomCode.formula] using
          (provable_axiom (.equalityReflexive (.successor .zero)))
      have smaller : number / 2 < number := by omega
      have bit : (if number % 2 = 0 then Term.zero else Term.successor .zero) =
          numeral (number % 2) := by
        by_cases even : number % 2 = 0
        · simp [even, numeral]
        · have odd : number % 2 = 1 := by omega
          simp [odd, numeral]
      have expanded : compactNumeral number =
          .add (.multiply (numeral 2) (compactNumeral (number / 2)))
            (numeral (number % 2)) := by
        rw [compactNumeral]
        simp [zero, one, bit]
      have multiplied : Provable (.equal
          (.multiply (numeral 2) (compactNumeral (number / 2)))
          (.multiply (numeral 2) (numeral (number / 2)))) := by
        simpa only [Term.substitute, atZero, numeral_substitute] using
          (provable_eq_context (.multiply (numeral 2) (.bound 0))
            (compactNumeral (number / 2)) (numeral (number / 2))
            (hypothesis (number / 2) smaller))
      have product : Provable (.equal
          (.multiply (numeral 2) (compactNumeral (number / 2)))
          (numeral (2 * (number / 2)))) :=
        provable_eq_trans multiplied (multiplication_numerals 2 (number / 2))
      have added : Provable (.equal
          (.add (.multiply (numeral 2) (compactNumeral (number / 2)))
            (numeral (number % 2)))
          (.add (numeral (2 * (number / 2)))
            (numeral (number % 2)))) := by
        simpa only [Term.substitute, atZero, numeral_substitute] using
          (provable_eq_context (.add (.bound 0) (numeral (number % 2)))
            (.multiply (numeral 2) (compactNumeral (number / 2)))
            (numeral (2 * (number / 2))) product)
      have summed := addition_numerals (2 * (number / 2)) (number % 2)
      have reconstructed : 2 * (number / 2) + number % 2 = number := by omega
      simpa only [expanded, reconstructed] using provable_eq_trans added summed

#print axioms provable_eq_context
#print axioms provable_call_congr
#print axioms PRCode.provable_numeric
#print axioms multiplication_numerals
#print axioms compactNumeral_provable

end Kafes.Aritmetik
