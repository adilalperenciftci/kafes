import AritmetikLob.KurallarPR

namespace Kafes.Aritmetik

theorem lobAuxReadTheorem (value : Nat) (sound : lobAuxJudgmentSound value) :
    lobReadTheoremCode value = 0 ∨
      ∃ formula : Formula,
        value = lobTheoremCode formula.code + 1 ∧ Provable formula := by
  rcases sound with invalid | proven | substitution | shift | data | composition
  · exact Or.inl (by simp [invalid, lobReadTheoremCode])
  · exact Or.inr proven
  · obtain ⟨sort, mode, depth, term, source, target, code, _⟩ := substitution
    apply Or.inl
    rw [code]
    exact lobReadTheoremCode_substitution sort mode depth term source target
  · obtain ⟨depth, source, target, code, _⟩ := shift
    exact Or.inl (by rw [code]; exact lobReadTheoremCode_shift depth source target)
  · obtain ⟨raw, code⟩ := data
    exact Or.inl (by rw [code]; exact lobReadTheoremCode_data raw)
  · obtain ⟨arguments, functions, output, code, _⟩ := composition
    exact Or.inl (by rw [code]; simp [lobReadTheoremCode, lobCompositionCode,
      cantorLeft_pair])

theorem lobAux_mp_sound (first second functionCode : Nat)
    (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second) :
    lobAuxJudgmentSound (lobRule 0 first second functionCode) := by
  rcases lobAuxReadTheorem first firstSound with rejected | ⟨implication, code, proof⟩
  · rw [lobRule_mp]
    exact Or.inl (by simp [lobMPCode, rejected, lobConclusionToCantor,
      cantorModusPonensCode, lobConclusionToBit, lobWriteTheoremCode])
  · rcases lobAuxReadTheorem second secondSound with rejected | ⟨premise, secondCode, secondProof⟩
    · rw [lobRule_mp]
      exact Or.inl (by simp [lobMPCode, rejected, lobConclusionToCantor,
        cantorModusPonensCode, lobConclusionToBit, lobWriteTheoremCode])
    · rw [code, secondCode]
      rcases lobRule_mp_local implication premise functionCode proof secondProof with
        rejected | ⟨conclusion, accepted, conclusionProof⟩
      · exact Or.inl rejected
      · exact Or.inr (Or.inl ⟨conclusion, accepted, conclusionProof⟩)

theorem lobAux_gen_sound (first second functionCode : Nat)
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound (lobRule 1 first second functionCode) := by
  rcases lobAuxReadTheorem first firstSound with rejected | ⟨formula, code, proof⟩
  · rw [lobRule_gen]
    exact Or.inl (by simp [lobGenCode, rejected, lobConclusionToCantor,
      cantorUniversalCode, lobConclusionToBit, lobWriteTheoremCode])
  · rw [code]
    obtain ⟨accepted, universalProof⟩ :=
      lobRule_gen_sound formula second functionCode proof
    exact Or.inr (Or.inl ⟨.universal formula, accepted, universalProof⟩)

theorem lobAux_reflect_sound (function : PRCode)
    (wellFormed : function.WellFormed) (binary : function.arity = 2)
    (firstChild first second : Nat)
    (firstValue : first = function.eval [firstChild, function.code])
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound (lobRule 2 first second function.code) := by
  rcases lobAuxReadTheorem first firstSound with rejected | ⟨formula, code, _⟩
  · rw [lobRule_reflect]
    exact Or.inl (by simp [lobReflectCode, rejected])
  · have accepted : function.eval [firstChild, function.code] =
        lobTheoremCode formula.code + 1 := firstValue.symm.trans code
    rw [code]
    obtain ⟨result, boxProof⟩ :=
      lobRule_reflect_sound function wellFormed binary formula firstChild second accepted
    exact Or.inr (Or.inl ⟨lobBoxBy function formula, result, boxProof⟩)

theorem lobAux_rule_sound_of_extra (function : PRCode)
    (wellFormed : function.WellFormed) (binary : function.arity = 2)
    (tag firstChild first second : Nat)
    (firstValue : first = function.eval [firstChild, function.code])
    (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second)
    (extraSound : ∀ index, 3 ≤ index →
      lobAuxJudgmentSound (lobRule index first second function.code)) :
    lobAuxJudgmentSound (lobRule tag first second function.code) := by
  by_cases isMP : tag = 0
  · subst tag
    exact lobAux_mp_sound first second function.code firstSound secondSound
  by_cases isGen : tag = 1
  · subst tag
    exact lobAux_gen_sound first second function.code firstSound
  by_cases isReflect : tag = 2
  · subst tag
    exact lobAux_reflect_sound function wellFormed binary
      firstChild first second firstValue firstSound
  · exact extraSound tag (by omega)

theorem lobAux_extra_sound_of_middle (tag first second functionCode : Nat)
    (lower : 3 ≤ tag) (firstSound : lobAuxJudgmentSound first)
    (middleSound : ∀ index, 5 ≤ index → index ≤ 31 →
      lobAuxJudgmentSound (lobRule index first second functionCode)) :
    lobAuxJudgmentSound (lobRule tag first second functionCode) := by
  by_cases isNil : tag = 3
  · subst tag
    exact lobRule_composition_nil_sound first second functionCode
  by_cases isCons : tag = 4
  · subst tag
    exact lobRule_composition_cons_sound first second functionCode firstSound
  by_cases isData : 31 < tag
  · have equals : tag = (tag - 32) + 32 := by omega
    rw [equals]
    exact lobRule_data_sound (tag - 32) first second functionCode
  · exact middleSound tag (by omega) (by omega)

theorem lobAux_middle_sound_current (tag first second functionCode : Nat)
    (lower : 5 ≤ tag) (upper : tag ≤ 31)
    (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second) :
    lobAuxJudgmentSound (lobRule tag first second functionCode) := by
  exact lobRule_high_sound tag first second functionCode (by omega)
    firstSound secondSound

end Kafes.Aritmetik
