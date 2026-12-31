import AritmetikLob.AgacTasinim
import AritmetikLob.KurallarPR

namespace Kafes.Aritmetik

noncomputable def lobSelectedCode : PRCode :=
  lobTreeFunctionCode lobLeafRuleProgram lobRuleProgram

theorem lobSelectedCode_wellFormed : lobSelectedCode.WellFormed :=
  lobTreeValueCode_wellFormed lobLeafRuleProgram lobRuleProgram
    lobLeafRuleProgram_wellFormed lobLeafRuleProgram_arity
    lobRuleProgram_wellFormed lobRuleProgram_arity

theorem lobSelectedCode_arity : lobSelectedCode.arity = 2 :=
  lobValueCode_arity _

def lobTheoremTerm (formula : Formula) : Term :=
  .successor (compactNumeral (lobTheoremCode formula.code))

theorem lobTheoremTerm_numeral (formula : Formula) :
    Provable (.equal (lobTheoremTerm formula)
      (numeral (lobTheoremCode formula.code + 1))) := by
  change Provable (.equal
    (.successor (compactNumeral (lobTheoremCode formula.code)))
    (.successor (numeral (lobTheoremCode formula.code))))
  exact provable_eq_successor
    (compactNumeral_provable (lobTheoremCode formula.code))

theorem lobRule_mp_numeric (function : PRCode)
    (premise conclusion : Formula) :
    Provable (.equal
      (.call lobRuleProgram (.cons .zero
        (.cons (lobTheoremTerm (.implies premise conclusion))
        (.cons (lobTheoremTerm premise)
        (.cons (compactNumeral function.code) .nil)))))
      (lobTheoremTerm conclusion)) := by
  let implication := lobTheoremCode (Formula.implies premise conclusion).code + 1
  let antecedent := lobTheoremCode premise.code + 1
  let result := lobTheoremCode conclusion.code + 1
  have inputs : TermwiseProvableEq
      [Term.zero, lobTheoremTerm (.implies premise conclusion),
        lobTheoremTerm premise, compactNumeral function.code]
      [numeral 0, numeral implication, numeral antecedent,
        numeral function.code] := by
    exact .cons (provable_axiom (.equalityReflexive .zero))
      (.cons (lobTheoremTerm_numeral (.implies premise conclusion))
      (.cons (lobTheoremTerm_numeral premise)
      (.cons (compactNumeral_provable function.code) .nil)))
  have converted : Provable (.equal
      (.call lobRuleProgram (.cons .zero
        (.cons (lobTheoremTerm (.implies premise conclusion))
        (.cons (lobTheoremTerm premise)
        (.cons (compactNumeral function.code) .nil)))))
      (.call lobRuleProgram (TermArgs.numerals
        [0, implication, antecedent, function.code]))) := by
    simpa [TermArgs.numerals, TermArgs.fromList] using
      (provable_call_congr lobRuleProgram inputs [])
  have accepted : lobRuleProgram.eval
      [0, implication, antecedent, function.code] = result := by
    rw [lobRuleProgram_eval, lobRule_mp]
    exact lobMPCode_implies premise conclusion
  have numeric := PRCode.provable_numeric lobRuleProgram
    lobRuleProgram_wellFormed
    [0, implication, antecedent, function.code]
    (by simp [lobRuleProgram_arity])
  rw [accepted] at numeric
  exact provable_eq_trans converted
    (provable_eq_trans numeric
      (provable_eq_symm (lobTheoremTerm_numeral conclusion)))

theorem lobRule_reflect_numeric (function : PRCode) (formula : Formula) :
    Provable (.equal
      (.call lobRuleProgram (.cons (numeral 2)
        (.cons (lobTheoremTerm formula)
        (.cons (lobTheoremTerm formula)
        (.cons (compactNumeral function.code) .nil)))))
      (lobTheoremTerm (lobBoxBy function formula))) := by
  let input := lobTheoremCode formula.code + 1
  let result := lobTheoremCode (lobBoxBy function formula).code + 1
  have inputs : TermwiseProvableEq
      [numeral 2, lobTheoremTerm formula, lobTheoremTerm formula,
        compactNumeral function.code]
      [numeral 2, numeral input, numeral input, numeral function.code] :=
    .cons (provable_axiom (.equalityReflexive (numeral 2)))
      (.cons (lobTheoremTerm_numeral formula)
      (.cons (lobTheoremTerm_numeral formula)
      (.cons (compactNumeral_provable function.code) .nil)))
  have converted : Provable (.equal
      (.call lobRuleProgram (.cons (numeral 2)
        (.cons (lobTheoremTerm formula)
        (.cons (lobTheoremTerm formula)
        (.cons (compactNumeral function.code) .nil)))))
      (.call lobRuleProgram (TermArgs.numerals
        [2, input, input, function.code]))) := by
    simpa [TermArgs.numerals, TermArgs.fromList] using
      (provable_call_congr lobRuleProgram inputs [])
  have accepted : lobRuleProgram.eval
      [2, input, input, function.code] = result := by
    rw [lobRuleProgram_eval, lobRule_reflect]
    exact lobReflectCode_box function formula
  have numeric := PRCode.provable_numeric lobRuleProgram
    lobRuleProgram_wellFormed [2, input, input, function.code]
    (by simp [lobRuleProgram_arity])
  rw [accepted] at numeric
  exact provable_eq_trans converted
    (provable_eq_trans numeric
      (provable_eq_symm (lobTheoremTerm_numeral (lobBoxBy function formula))))

theorem lobSelected_hbl2 (premise conclusion : Formula) :
    Provable (.implies (lobBoxBy lobSelectedCode (.implies premise conclusion))
      (.implies (lobBoxBy lobSelectedCode premise)
        (lobBoxBy lobSelectedCode conclusion))) := by
  change Provable (.implies
    (lobTreeBox lobSelectedCode (.implies premise conclusion))
    (.implies (lobTreeBox lobSelectedCode premise)
      (lobTreeBox lobSelectedCode conclusion)))
  exact lobTree_hbl2_if_numeric lobSelectedCode
    lobLeafRuleProgram lobRuleProgram rfl premise conclusion
    (by simpa only [lobJudgmentTerm, lobTheoremTerm, lobTheoremCode] using
      (lobRule_mp_numeric lobSelectedCode premise conclusion))

theorem lobSelected_hbl3 (formula : Formula) :
    Provable (.implies (lobBoxBy lobSelectedCode formula)
      (lobBoxBy lobSelectedCode (lobBoxBy lobSelectedCode formula))) := by
  change Provable (.implies (lobTreeBox lobSelectedCode formula)
    (lobTreeBox lobSelectedCode (lobTreeBox lobSelectedCode formula)))
  exact lobTree_hbl3_if_numeric lobSelectedCode
    lobLeafRuleProgram lobRuleProgram rfl formula
    (by simpa only [lobJudgmentTerm, lobTheoremTerm, lobTheoremCode,
      lobTreeBox, lobTreeMatrix, lobBoxBy] using
      (lobRule_reflect_numeric lobSelectedCode formula))

end Kafes.Aritmetik
