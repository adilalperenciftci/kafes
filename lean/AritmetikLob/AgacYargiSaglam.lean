import AritmetikLob.AgacSaglam
import AritmetikLob.AgacTamlik
import AritmetikLob.KurallarPR

namespace Kafes.Aritmetik

theorem lobAuxJudgmentSound_provable (value : Nat) (formula : Formula)
    (sound : lobAuxJudgmentSound value)
    (accepted : value = lobTheoremCode formula.code + 1) :
    Provable formula := by
  rcases sound with invalid | proven | substitution | shift | data | composition
  · omega
  · obtain ⟨proved, code, proof⟩ := proven
    exact lobJudgmentSound_provable value formula
      (Or.inr ⟨proved, by simpa only [lobTheoremCode] using code, proof⟩)
      (by simpa only [lobTheoremCode] using accepted)
  · obtain ⟨sort, mode, depth, term, source, target, code, _⟩ := substitution
    have same : lobSubstitutionCode sort mode depth term source target =
        lobTheoremCode formula.code := by omega
    have tag := congrArg cantorLeft same
    rw [lobSubstitutionCode_type, lobTheoremCode_type] at tag
    omega
  · obtain ⟨depth, source, target, code, _⟩ := shift
    have same : lobShiftCode depth source target =
        lobTheoremCode formula.code := by omega
    have tag := congrArg cantorLeft same
    rw [lobShiftCode_type, lobTheoremCode_type] at tag
    omega
  · obtain ⟨raw, code⟩ := data
    have same : lobDataCode raw = lobTheoremCode formula.code := by omega
    have tag := congrArg cantorLeft same
    rw [lobDataCode_type, lobTheoremCode_type] at tag
    omega
  · obtain ⟨arguments, functions, output, code, _⟩ := composition
    have same : lobCompositionCode arguments functions output =
        lobTheoremCode formula.code := by omega
    have tag := congrArg cantorLeft same
    rw [lobCompositionCode_type, lobTheoremCode_type] at tag
    omega

theorem lobTree_box_sound_of_aux_rules (leafCode ruleCode : PRCode)
    (leafSound : ∀ leaf, lobAuxJudgmentSound (leafCode.eval [leaf]))
    (ruleSound : ∀ ruleIndex firstChild secondChild,
      lobAuxJudgmentSound ((lobTreeFunctionCode leafCode ruleCode).eval
        [firstChild, (lobTreeFunctionCode leafCode ruleCode).code]) →
      lobAuxJudgmentSound ((lobTreeFunctionCode leafCode ruleCode).eval
        [secondChild, (lobTreeFunctionCode leafCode ruleCode).code]) →
      lobAuxJudgmentSound (ruleCode.eval
        [ruleIndex,
          (lobTreeFunctionCode leafCode ruleCode).eval
            [firstChild, (lobTreeFunctionCode leafCode ruleCode).code],
          (lobTreeFunctionCode leafCode ruleCode).eval
            [secondChild, (lobTreeFunctionCode leafCode ruleCode).code],
          (lobTreeFunctionCode leafCode ruleCode).code]))
    (formula : Formula) :
    (lobBoxBy (lobTreeFunctionCode leafCode ruleCode) formula).TrueInStandard →
      Provable formula := by
  intro truth
  obtain ⟨witness, accepted⟩ :=
    (lobBoxBy_truth (lobTreeFunctionCode leafCode ruleCode)
      formula (fun _ => 0)).mp (truth (fun _ => 0))
  exact lobAuxJudgmentSound_provable _ formula
    (lobTreeSound_of_rules_for lobAuxJudgmentSound leafCode ruleCode
      leafSound ruleSound witness) accepted

theorem lobTree_box_iff_of_axiom_and_sound (leafCode : PRCode)
    (leafWellFormed : leafCode.WellFormed) (leafUnary : leafCode.arity = 1)
    (axiomComplete : ∀ axiomCode : AxiomCode,
      ∃ proofCode,
        (lobTreeFunctionCode leafCode lobRuleProgram).eval
          [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
            lobTheoremCode axiomCode.formula.code + 1)
    (sound : ∀ proofCode,
      lobAuxJudgmentSound
        ((lobTreeFunctionCode leafCode lobRuleProgram).eval
          [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code]))
    (formula : Formula) :
    (lobBoxBy (lobTreeFunctionCode leafCode lobRuleProgram) formula).TrueInStandard ↔
      Provable formula := by
  constructor
  · intro truth
    obtain ⟨proofCode, accepted⟩ :=
      (lobBoxBy_truth (lobTreeFunctionCode leafCode lobRuleProgram)
        formula (fun _ => 0)).mp (truth (fun _ => 0))
    exact lobAuxJudgmentSound_provable _ formula
      (sound proofCode) accepted
  · intro proved
    exact provable_sound (lobTree_hbl1_of_axiom leafCode
      leafWellFormed leafUnary axiomComplete proved)

end Kafes.Aritmetik
