import AritmetikLob.AgacYaprakBag
import AritmetikLob.AgacKosegen

namespace Kafes.Aritmetik

def lobCompleteSelectedAxiomComplete : Prop :=
  ∀ axiomCode : AxiomCode,
    ∃ proofCode,
      lobCompleteSelectedCode.eval
        [proofCode, lobCompleteSelectedCode.code] =
          lobTheoremCode axiomCode.formula.code + 1

theorem lobCompleteSelected_hbl1_of_axiom
    (axiomComplete : lobCompleteSelectedAxiomComplete)
    {formula : Formula} (proved : Provable formula) :
    Provable (lobBoxBy lobCompleteSelectedCode formula) :=
  lobTree_hbl1_of_axiom lobCompleteLeafProgram
    lobCompleteLeafProgram_wellFormed lobCompleteLeafProgram_arity
    axiomComplete proved

theorem lobCompleteSelected_box_iff_of_axiom
    (axiomComplete : lobCompleteSelectedAxiomComplete)
    (formula : Formula) :
    (lobBoxBy lobCompleteSelectedCode formula).TrueInStandard ↔
      Provable formula := by
  constructor
  · exact lobCompleteSelected_box_sound formula
  · intro proved
    exact provable_sound
      (lobCompleteSelected_hbl1_of_axiom axiomComplete proved)

theorem lobCompleteSelected_lob_of_axiom
    (axiomComplete : lobCompleteSelectedAxiomComplete)
    (formula : Formula) (closed : formula.Closed) :
    Provable (.implies
      (lobBoxBy lobCompleteSelectedCode
        (.implies (lobBoxBy lobCompleteSelectedCode formula) formula))
      (lobBoxBy lobCompleteSelectedCode formula)) :=
  lob_of_box_hbl (lobBoxBy lobCompleteSelectedCode)
    (fun {_} proof => lobCompleteSelected_hbl1_of_axiom axiomComplete proof)
    lobCompleteSelected_hbl2 lobCompleteSelected_hbl3
    (lobBoxBy_diagonal lobCompleteSelectedCode) formula closed

theorem lobCompleteSelected_reflection_iff_of_axiom
    (axiomComplete : lobCompleteSelectedAxiomComplete)
    (formula : Formula) (closed : formula.Closed) :
    Provable (.implies (lobBoxBy lobCompleteSelectedCode formula) formula) ↔
      Provable formula :=
  reflection_iff_of_box_hbl (lobBoxBy lobCompleteSelectedCode)
    (fun {_} proof => lobCompleteSelected_hbl1_of_axiom axiomComplete proof)
    lobCompleteSelected_hbl2 lobCompleteSelected_hbl3
    (lobBoxBy_diagonal lobCompleteSelectedCode) formula closed

theorem lobCompleteSelected_consistency_true :
    (Formula.implies (lobBoxBy lobCompleteSelectedCode Formula.bottom)
      Formula.bottom).TrueInStandard := by
  intro environment
  have noBox :
      ¬(lobBoxBy lobCompleteSelectedCode Formula.bottom).TrueIn environment := by
    intro truth
    obtain ⟨witness, accepted⟩ :=
      (lobBoxBy_truth lobCompleteSelectedCode .bottom environment).mp truth
    have standard :
        (lobBoxBy lobCompleteSelectedCode .bottom).TrueInStandard := by
      intro otherEnvironment
      exact (lobBoxBy_truth lobCompleteSelectedCode .bottom
        otherEnvironment).mpr ⟨witness, accepted⟩
    exact consistent (lobCompleteSelected_box_sound .bottom standard)
  exact noBox

theorem lobCompleteSelected_box_bottom_unprovable :
    ¬Provable (lobBoxBy lobCompleteSelectedCode .bottom) := by
  intro proved
  exact consistent (lobCompleteSelected_box_sound .bottom
    (provable_sound proved))

theorem lobCompleteSelected_double_negation_unprovable :
    ¬Provable ((lobBoxBy lobCompleteSelectedCode .bottom).negate.negate) := by
  intro doubleNegated
  apply lobCompleteSelected_box_bottom_unprovable
  exact provable_mp
    (provable_axiom (.doubleNegation (lobBoxBy lobCompleteSelectedCode .bottom)))
    doubleNegated

theorem lobCompleteSelected_consistency_of_axiom
    (axiomComplete : lobCompleteSelectedAxiomComplete) :
    (Formula.implies (lobBoxBy lobCompleteSelectedCode Formula.bottom)
      Formula.bottom).TrueInStandard ∧
    ¬Provable (.implies (lobBoxBy lobCompleteSelectedCode .bottom) .bottom) ∧
    ¬Provable ((lobBoxBy lobCompleteSelectedCode .bottom).negate.negate) := by
  constructor
  · exact lobCompleteSelected_consistency_true
  constructor
  · exact consistency_unprovable_of_box_hbl
      (lobBoxBy lobCompleteSelectedCode)
      (fun {_} proof => lobCompleteSelected_hbl1_of_axiom axiomComplete proof)
      lobCompleteSelected_hbl2 lobCompleteSelected_hbl3
      (lobBoxBy_diagonal lobCompleteSelectedCode)
  · exact lobCompleteSelected_double_negation_unprovable

theorem lobCompleteSelected_axiomComplete :
    lobCompleteSelectedAxiomComplete := by
  unfold lobCompleteSelectedAxiomComplete
  apply lobCompleteSelected_axiom_of_three
  · intro body first second
    simpa only [lobCompleteSelectedCode] using
      (lobTree_equalitySubstitution_eval lobCompleteLeafProgram
        body first second)
  · intro body term
    simpa only [lobCompleteSelectedCode] using
      (lobTree_universalEliminate_eval lobCompleteLeafProgram body term)
  · intro body
    simpa only [lobCompleteSelectedCode] using
      (lobTree_induction_eval lobCompleteLeafProgram body)

theorem lobCompleteSelected_box_closed (formula : Formula) :
    (lobBoxBy lobCompleteSelectedCode formula).Closed :=
  lobBoxBy_closed lobCompleteSelectedCode formula

theorem lobCompleteSelected_hbl1 {formula : Formula}
    (proved : Provable formula) :
    Provable (lobBoxBy lobCompleteSelectedCode formula) :=
  lobCompleteSelected_hbl1_of_axiom
    lobCompleteSelected_axiomComplete proved

theorem lobCompleteSelected_box_iff (formula : Formula) :
    (lobBoxBy lobCompleteSelectedCode formula).TrueInStandard ↔
      Provable formula :=
  lobCompleteSelected_box_iff_of_axiom
    lobCompleteSelected_axiomComplete formula

theorem lobCompleteSelected_lob (formula : Formula)
    (closed : formula.Closed) :
    Provable (.implies
      (lobBoxBy lobCompleteSelectedCode
        (.implies (lobBoxBy lobCompleteSelectedCode formula) formula))
      (lobBoxBy lobCompleteSelectedCode formula)) :=
  lobCompleteSelected_lob_of_axiom
    lobCompleteSelected_axiomComplete formula closed

theorem lobCompleteSelected_reflection_iff (formula : Formula)
    (closed : formula.Closed) :
    Provable (.implies (lobBoxBy lobCompleteSelectedCode formula) formula) ↔
      Provable formula :=
  lobCompleteSelected_reflection_iff_of_axiom
    lobCompleteSelected_axiomComplete formula closed

theorem lobCompleteSelected_consistency :
    (Formula.implies (lobBoxBy lobCompleteSelectedCode Formula.bottom)
      Formula.bottom).TrueInStandard ∧
    ¬Provable (.implies (lobBoxBy lobCompleteSelectedCode .bottom) .bottom) ∧
    ¬Provable ((lobBoxBy lobCompleteSelectedCode .bottom).negate.negate) :=
  lobCompleteSelected_consistency_of_axiom
    lobCompleteSelected_axiomComplete

end Kafes.Aritmetik
