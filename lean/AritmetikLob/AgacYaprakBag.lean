import AritmetikLob.YaprakPR
import AritmetikLob.AgacTamlik
import AritmetikLob.AgacYargiTamlik
import AritmetikLob.AgacKuralSaglam
import AritmetikLob.AgacYargiSaglam

namespace Kafes.Aritmetik

def lobCompleteLeafRule (input : Nat) : Nat :=
  lobWriteTheoremCode (lobDirectLeafConclusion input)

theorem lobCompleteLeafRule_primrec : Primrec lobCompleteLeafRule :=
  (lobWriteTheoremCode_primrec.comp
    lobDirectLeafConclusion_primrec).of_eq (fun _ => rfl)

noncomputable def lobCompleteLeafProgram : PRCode :=
  (PRCode.from_primrec_unary lobCompleteLeafRule_primrec).choose

theorem lobCompleteLeafProgram_wellFormed :
    lobCompleteLeafProgram.WellFormed :=
  (PRCode.from_primrec_unary lobCompleteLeafRule_primrec).choose_spec.1

theorem lobCompleteLeafProgram_arity :
    lobCompleteLeafProgram.arity = 1 :=
  (PRCode.from_primrec_unary lobCompleteLeafRule_primrec).choose_spec.2.1

theorem lobCompleteLeafProgram_eval (input : Nat) :
    lobCompleteLeafProgram.eval [input] = lobCompleteLeafRule input :=
  (PRCode.from_primrec_unary lobCompleteLeafRule_primrec).choose_spec.2.2 input

theorem lobCompleteLeafRule_sound (input : Nat)
    (accepted : lobCompleteLeafRule input ≠ 0) :
    ∃ formula : Formula,
      lobCompleteLeafRule input = lobTheoremCode formula.code + 1 ∧
      Provable formula := by
  by_cases rejected : lobDirectLeafConclusion input = 0
  · exact False.elim
      (accepted (by simp [lobCompleteLeafRule, rejected, lobWriteTheoremCode]))
  obtain ⟨axiomCode, _, conclusion⟩ :=
    lobDirectLeafConclusion_sound input rejected
  refine ⟨axiomCode.formula, ?_, provable_axiom axiomCode⟩
  rw [lobCompleteLeafRule, conclusion, lobWriteTheoremCode_theorem]

theorem lobCompleteLeafProgram_direct (axiomCode : AxiomCode)
    (direct : lobDirectAxiom axiomCode) :
    lobCompleteLeafProgram.eval [axiomCode.code] =
      lobTheoremCode axiomCode.formula.code + 1 := by
  rw [lobCompleteLeafProgram_eval, lobCompleteLeafRule,
    lobDirectLeafConclusion_complete axiomCode direct,
    lobWriteTheoremCode_theorem]

noncomputable def lobCompleteSelectedCode : PRCode :=
  lobTreeFunctionCode lobCompleteLeafProgram lobRuleProgram

theorem lobCompleteSelectedCode_wellFormed :
    lobCompleteSelectedCode.WellFormed :=
  lobTreeValueCode_wellFormed lobCompleteLeafProgram lobRuleProgram
    lobCompleteLeafProgram_wellFormed lobCompleteLeafProgram_arity
    lobRuleProgram_wellFormed lobRuleProgram_arity

theorem lobCompleteSelectedCode_arity : lobCompleteSelectedCode.arity = 2 :=
  lobValueCode_arity _

theorem lobCompleteSelectedCode_direct (axiomCode : AxiomCode)
    (direct : lobDirectAxiom axiomCode) :
    ∃ proofCode,
      lobCompleteSelectedCode.eval
        [proofCode, lobCompleteSelectedCode.code] =
          lobTheoremCode axiomCode.formula.code + 1 := by
  refine ⟨cantorPair 0 axiomCode.code, ?_⟩
  simpa only [lobCompleteSelectedCode, lobTreeFunctionCode,
    lobTreeValueCode_leaf_eval] using
    lobCompleteLeafProgram_direct axiomCode direct

theorem lobCompleteLeafProgram_aux_sound (leaf : Nat) :
    lobAuxJudgmentSound (lobCompleteLeafProgram.eval [leaf]) := by
  rw [lobCompleteLeafProgram_eval]
  by_cases rejected : lobCompleteLeafRule leaf = 0
  · exact Or.inl rejected
  · obtain ⟨formula, code, proof⟩ :=
      lobCompleteLeafRule_sound leaf rejected
    exact Or.inr (Or.inl ⟨formula, code, proof⟩)

theorem lobCompleteSelected_aux_sound (proofCode : Nat) :
    lobAuxJudgmentSound
      (lobCompleteSelectedCode.eval
        [proofCode, lobCompleteSelectedCode.code]) := by
  exact lobTreeSound_of_rules_for lobAuxJudgmentSound
    lobCompleteLeafProgram lobRuleProgram lobCompleteLeafProgram_aux_sound
    (fun tag firstChild secondChild firstSound secondSound => by
      rw [lobRuleProgram_eval]
      exact lobAux_rule_sound_of_extra lobCompleteSelectedCode
        lobCompleteSelectedCode_wellFormed lobCompleteSelectedCode_arity
        tag firstChild
        (lobCompleteSelectedCode.eval
          [firstChild, lobCompleteSelectedCode.code])
        (lobCompleteSelectedCode.eval
          [secondChild, lobCompleteSelectedCode.code])
        rfl firstSound secondSound
        (fun index lower =>
          lobAux_extra_sound_of_middle index _ _
            lobCompleteSelectedCode.code lower firstSound
            (fun middle middleLower middleUpper =>
              lobAux_middle_sound_current middle _ _
                lobCompleteSelectedCode.code middleLower middleUpper
                firstSound secondSound))) proofCode

theorem lobCompleteSelected_box_sound (formula : Formula) :
    (lobBoxBy lobCompleteSelectedCode formula).TrueInStandard →
      Provable formula := by
  intro truth
  obtain ⟨witness, accepted⟩ :=
    (lobBoxBy_truth lobCompleteSelectedCode formula (fun _ => 0)).mp
      (truth (fun _ => 0))
  exact lobAuxJudgmentSound_provable _ formula
    (lobCompleteSelected_aux_sound witness) accepted

theorem lobCompleteSelected_hbl2 (premise conclusion : Formula) :
    Provable (.implies
      (lobBoxBy lobCompleteSelectedCode (.implies premise conclusion))
      (.implies (lobBoxBy lobCompleteSelectedCode premise)
        (lobBoxBy lobCompleteSelectedCode conclusion))) := by
  change Provable (.implies
    (lobTreeBox lobCompleteSelectedCode (.implies premise conclusion))
    (.implies (lobTreeBox lobCompleteSelectedCode premise)
      (lobTreeBox lobCompleteSelectedCode conclusion)))
  exact lobTree_hbl2_if_numeric lobCompleteSelectedCode
    lobCompleteLeafProgram lobRuleProgram rfl premise conclusion
    (by simpa only [lobJudgmentTerm, lobTheoremTerm, lobTheoremCode] using
      (lobRule_mp_numeric lobCompleteSelectedCode premise conclusion))

theorem lobCompleteSelected_hbl3 (formula : Formula) :
    Provable (.implies (lobBoxBy lobCompleteSelectedCode formula)
      (lobBoxBy lobCompleteSelectedCode
        (lobBoxBy lobCompleteSelectedCode formula))) := by
  change Provable (.implies (lobTreeBox lobCompleteSelectedCode formula)
    (lobTreeBox lobCompleteSelectedCode
      (lobTreeBox lobCompleteSelectedCode formula)))
  exact lobTree_hbl3_if_numeric lobCompleteSelectedCode
    lobCompleteLeafProgram lobRuleProgram rfl formula
    (by simpa only [lobJudgmentTerm, lobTheoremTerm, lobTheoremCode,
      lobTreeBox, lobTreeMatrix, lobBoxBy] using
      (lobRule_reflect_numeric lobCompleteSelectedCode formula))

theorem lobCompleteSelected_composition (outer : PRCode)
    (functions : PRArgs) (arity : Nat) (arguments : TermArgs) :
    ∃ proofCode,
      lobCompleteSelectedCode.eval
        [proofCode, lobCompleteSelectedCode.code] =
          lobTheoremCode (AxiomCode.primitiveComposition
            outer functions arity arguments).formula.code + 1 :=
  lobTree_composition_axiom_eval lobCompleteLeafProgram
    outer functions arity arguments

theorem lobCompleteSelected_axiom_of_three
    (equality : ∀ body first second,
      ∃ proofCode,
        lobCompleteSelectedCode.eval
          [proofCode, lobCompleteSelectedCode.code] =
            lobTheoremCode (AxiomCode.equalitySubstitution
              body first second).formula.code + 1)
    (universal : ∀ body term,
      ∃ proofCode,
        lobCompleteSelectedCode.eval
          [proofCode, lobCompleteSelectedCode.code] =
            lobTheoremCode (AxiomCode.universalEliminate
              body term).formula.code + 1)
    (induction : ∀ body,
      ∃ proofCode,
        lobCompleteSelectedCode.eval
          [proofCode, lobCompleteSelectedCode.code] =
            lobTheoremCode (AxiomCode.induction body).formula.code + 1) :
    ∀ axiomCode : AxiomCode,
      ∃ proofCode,
        lobCompleteSelectedCode.eval
          [proofCode, lobCompleteSelectedCode.code] =
            lobTheoremCode axiomCode.formula.code + 1 := by
  intro axiomCode
  cases axiomCode with
  | equalitySubstitution body first second => exact equality body first second
  | universalEliminate body term => exact universal body term
  | primitiveComposition outer functions arity arguments =>
      exact lobCompleteSelected_composition outer functions arity arguments
  | induction body => exact induction body
  | _ => exact lobCompleteSelectedCode_direct _ (by simp [lobDirectAxiom])

end Kafes.Aritmetik
