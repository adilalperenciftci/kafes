import Aritmetik.Niceleyici
import Aritmetik.Kosegen

namespace Kafes.Aritmetik

theorem Formula.shift_successor (formula : Formula) :
    formula.shift.substitute atSuccessor = formula.shift := by
  simp only [Formula.shift, Formula.substitute_twice]
  rfl

theorem provable_shift_generalize (formula : Formula) :
    Provable (.implies formula (.universal formula.shift)) := by
  have base : formula.shift.instantiate .zero = formula :=
    Formula.shift_instantiate formula .zero
  have progression :
      formula.shift.substitute atSuccessor = formula.shift :=
    Formula.shift_successor formula
  have induction : Provable (.implies formula
      (.implies (.universal (.implies formula.shift formula.shift))
        (.universal formula.shift))) := by
    simpa only [AxiomCode.formula, inductionSchema, base, progression] using
      (provable_axiom (.induction formula.shift))
  have identity : Provable (.universal
      (.implies formula.shift formula.shift)) :=
    provable_universal (provable_identity formula.shift)
  exact provable_under
    (provable_mp (provable_axiom (.weaken _ formula)) identity)
    induction

theorem provable_universal_under_shift (premise conclusion : Formula)
    (given : Provable (.universal (.implies premise.shift conclusion))) :
    Provable (.implies premise (.universal conclusion)) :=
  provable_compose (provable_shift_generalize premise)
    (provable_mp
      (provable_axiom (.universalDistribute premise.shift conclusion)) given)

theorem existential_elimination_schema (body conclusion : Formula)
    (closed : conclusion.Closed) :
    Provable (.implies (.universal (.implies body conclusion))
      (.implies (Formula.exists body) conclusion)) := by
  let rule := Formula.universal (.implies body conclusion)
  have universalContraposition : Provable (.implies rule
      (.universal (.implies conclusion.negate body.negate))) :=
    provable_mp
      (provable_axiom (.universalDistribute
        (.implies body conclusion)
        (.implies conclusion.negate body.negate)))
      (provable_universal (provable_contraposition body conclusion))
  have universalNegative : Provable (.implies
      (.universal (.implies conclusion.negate body.negate))
      (.implies (.universal conclusion.negate)
        (.universal body.negate))) :=
    provable_axiom (.universalDistribute conclusion.negate body.negate)
  have negative : Provable (.implies rule
      (.implies conclusion.negate (.universal body.negate))) :=
    provable_compose
      (provable_compose universalContraposition universalNegative)
      (provable_precompose (.universal body.negate)
        (provable_generalize_closed conclusion.negate
          (Formula.closed_negate closed)))
  have doubleNegative : Provable (.implies rule
      (.implies (Formula.exists body) conclusion.negate.negate)) :=
    provable_compose negative
      (provable_contraposition conclusion.negate (.universal body.negate))
  have removeDoubleNegative : Provable (.implies
      (.implies (Formula.exists body) conclusion.negate.negate)
      (.implies (Formula.exists body) conclusion)) := by
    have under : Provable (.implies (Formula.exists body)
        (.implies conclusion.negate.negate conclusion)) :=
      provable_mp (provable_axiom
        (.weaken _ (Formula.exists body)))
        (provable_axiom (.doubleNegation conclusion))
    exact provable_mp (provable_axiom
      (.distribute (Formula.exists body) conclusion.negate.negate conclusion))
      under
  exact provable_compose doubleNegative removeDoubleNegative

theorem provable_exists_two_transport (first second result : Formula)
    (witness : Term)
    (secondClosed : (Formula.exists second).Closed)
    (resultClosed : (Formula.exists result).Closed)
    (uniform : Provable (.universal (.implies first
      (.universal (.implies second (result.instantiate witness)))))) :
    Provable (.implies (Formula.exists first)
      (.implies (Formula.exists second) (Formula.exists result))) := by
  let output := Formula.exists result
  let inner := Formula.universal
    (.implies second (result.instantiate witness))
  let conclusion := Formula.implies (Formula.exists second) output
  have introduction : Provable
      (.implies (result.instantiate witness) output) :=
    provable_exists_intro result witness
  have under : Provable (.implies second
      (.implies (result.instantiate witness) output)) :=
    provable_mp (provable_axiom (.weaken _ second)) introduction
  have bodyLifted : Provable (.implies
      (.implies second (result.instantiate witness))
      (.implies second output)) :=
    provable_mp (provable_axiom
      (.distribute second (result.instantiate witness) output)) under
  have innerLifted : Provable (.implies inner
      (.universal (.implies second output))) :=
    provable_mp (provable_axiom
      (.universalDistribute
        (.implies second (result.instantiate witness))
        (.implies second output))) (provable_universal bodyLifted)
  have innerToConclusion : Provable (.implies inner conclusion) :=
    provable_compose innerLifted
      (existential_elimination_schema second output resultClosed)
  have underOuter : Provable (.implies first
      (.implies inner conclusion)) :=
    provable_mp (provable_axiom (.weaken _ first)) innerToConclusion
  have outerLifted : Provable (.implies
      (.implies first inner) (.implies first conclusion)) :=
    provable_mp (provable_axiom (.distribute first inner conclusion))
      underOuter
  have universallyLifted : Provable (.implies
      (.universal (.implies first inner))
      (.universal (.implies first conclusion))) :=
    provable_mp (provable_axiom
      (.universalDistribute (.implies first inner)
        (.implies first conclusion)))
      (provable_universal outerLifted)
  have conclusionClosed : conclusion.Closed := by
    intro replacement
    simp only [conclusion, output, Formula.substitute, secondClosed replacement,
      resultClosed replacement]
  exact existential_elimination conclusionClosed
    (provable_mp universallyLifted uniform)

#print axioms Formula.shift_successor
#print axioms provable_shift_generalize
#print axioms provable_universal_under_shift
#print axioms existential_elimination_schema
#print axioms provable_exists_two_transport

end Kafes.Aritmetik
