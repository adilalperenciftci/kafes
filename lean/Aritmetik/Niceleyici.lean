import Aritmetik.Ornek

namespace Kafes.Aritmetik

def Formula.Closed (formula : Formula) : Prop :=
  ∀ replacement, formula.substitute replacement = formula

theorem Formula.closed_negate {formula : Formula} (closed : formula.Closed) :
    formula.negate.Closed := by
  intro replacement
  simp only [Formula.negate, Formula.substitute, closed replacement]

theorem provable_axiom (code : AxiomCode) : Provable code.formula :=
  ⟨.fromAxiom code, rfl⟩

theorem provable_universal {formula : Formula} (given : Provable formula) :
    Provable (.universal formula) := by
  obtain ⟨proof, concluded⟩ := given
  exact ⟨.universal proof, by simp [Proof.conclusion, concluded]⟩

theorem provable_compose {first middle last : Formula}
    (one : Provable (.implies first middle))
    (two : Provable (.implies middle last)) :
    Provable (.implies first last) :=
  provable_mp
    (provable_mp (provable_axiom (.distribute first middle last))
      (provable_mp (provable_axiom (.weaken _ first)) two)) one

theorem provable_under {premise middle conclusion : Formula}
    (one : Provable (.implies premise middle))
    (two : Provable (.implies premise (.implies middle conclusion))) :
    Provable (.implies premise conclusion) :=
  provable_mp (provable_mp
    (provable_axiom (.distribute premise middle conclusion)) two) one

theorem provable_precompose {first middle : Formula} (last : Formula)
    (one : Provable (.implies first middle)) :
    Provable (.implies (.implies middle last) (.implies first last)) :=
  provable_under (provable_mp (provable_axiom
      (.weaken _ (.implies middle last))) one)
    (provable_compose
      (provable_axiom (.weaken (.implies middle last) first))
      (provable_axiom (.distribute first middle last)))

theorem provable_swap {first second conclusion : Formula}
    (given : Provable (.implies first (.implies second conclusion))) :
    Provable (.implies second (.implies first conclusion)) :=
  provable_compose (provable_axiom (.weaken second first))
    (provable_mp (provable_axiom (.distribute first second conclusion)) given)

theorem provable_identity (formula : Formula) :
    Provable (.implies formula formula) :=
  provable_mp
    (provable_mp (provable_axiom
      (.distribute formula (.implies formula formula) formula))
      (provable_axiom (.weaken formula (.implies formula formula))))
    (provable_axiom (.weaken formula formula))

theorem provable_contraposition (first second : Formula) :
    Provable (.implies (.implies first second)
      (.implies second.negate first.negate)) := by
  have initial :
      Provable (.implies second.negate (.implies first second.negate)) :=
    provable_axiom (.weaken second.negate first)
  have followup :
      Provable (.implies (.implies first second.negate)
        (.implies (.implies first second) first.negate)) :=
    provable_axiom (.distribute first second .bottom)
  exact provable_swap (provable_compose initial followup)

theorem provable_double_negate_intro (formula : Formula) :
    Provable (.implies formula formula.negate.negate) :=
  provable_swap (provable_identity formula.negate)

theorem provable_exists_intro (body : Formula) (witness : Term) :
    Provable (.implies (body.instantiate witness) (Formula.exists body)) := by
  have instantiated : body.negate.instantiate witness =
      (body.instantiate witness).negate := rfl
  have universalElimination : Provable (.implies
      (.universal body.negate) (body.instantiate witness).negate) := by
    simpa only [AxiomCode.formula, instantiated] using
      (provable_axiom (.universalEliminate body.negate witness))
  have contraposition : Provable (.implies
      (body.instantiate witness).negate.negate (Formula.exists body)) :=
    provable_mp
      (provable_contraposition (.universal body.negate)
        (body.instantiate witness).negate)
      universalElimination
  exact provable_compose
    (provable_double_negate_intro (body.instantiate witness)) contraposition

theorem provable_exists_from (body : Formula) (witness : Term)
    (given : Provable (body.instantiate witness)) :
    Provable (Formula.exists body) :=
  provable_mp (provable_exists_intro body witness) given

theorem provable_generalize_closed (formula : Formula) (closed : formula.Closed) :
    Provable (.implies formula (.universal formula)) := by
  have base : formula.instantiate .zero = formula := by
    exact closed (atZero .zero)
  have step : formula.substitute atSuccessor = formula := closed atSuccessor
  have induction :
      Provable (.implies formula
        (.implies (.universal (.implies formula formula)) (.universal formula))) := by
    simpa only [AxiomCode.formula, inductionSchema, base, step] using
      (provable_axiom (.induction formula))
  have progression : Provable (.universal (.implies formula formula)) :=
    provable_universal (provable_identity formula)
  exact provable_under
    (provable_mp (provable_axiom (.weaken _ formula)) progression) induction

theorem existential_elimination {body conclusion : Formula}
    (closed : conclusion.Closed)
    (given : Provable (.universal (.implies body conclusion))) :
    Provable (.implies (Formula.exists body) conclusion) := by
  have universalContraposition :
      Provable (.universal (.implies conclusion.negate body.negate)) :=
    provable_mp
      (provable_mp (provable_axiom
        (.universalDistribute (.implies body conclusion)
          (.implies conclusion.negate body.negate)))
        (provable_universal (provable_contraposition body conclusion)))
      given
  have distribute :
      Provable (.implies (.universal conclusion.negate)
        (.universal body.negate)) :=
    provable_mp
      (provable_axiom (.universalDistribute conclusion.negate body.negate))
      universalContraposition
  have negative : Provable (.implies conclusion.negate
      (.universal body.negate)) :=
    provable_compose
      (provable_generalize_closed conclusion.negate (Formula.closed_negate closed))
      distribute
  have doubleNegation :
      Provable (.implies (Formula.exists body)
        (.implies conclusion.negate .bottom)) :=
    provable_precompose .bottom negative
  exact provable_compose doubleNegation
    (provable_axiom (.doubleNegation conclusion))

theorem existential_elimination_false (body : Formula)
    (given : Provable (.implies body .bottom)) :
    Provable (.implies (Formula.exists body) .bottom) := by
  apply existential_elimination (conclusion := .bottom)
    (by intro replacement; rfl)
  exact provable_universal given

#print axioms provable_generalize_closed
#print axioms existential_elimination
#print axioms existential_elimination_false
#print axioms provable_exists_intro
#print axioms provable_exists_from

end Kafes.Aritmetik
