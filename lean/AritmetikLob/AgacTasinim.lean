import AritmetikLob.AgacHBL
import Aritmetik.HBLTanik

namespace Kafes.Aritmetik

def lobJudgmentTerm (formula : Formula) : Term :=
  .successor (compactNumeral (cantorPair 0 formula.code))

def lobTreeMatrix (function : PRCode) (formula : Formula) : Formula :=
  .equal (.call function (.cons (.bound 0)
    (.cons (compactNumeral function.code) .nil)))
    (lobJudgmentTerm formula)

def lobTreeBox (function : PRCode) (formula : Formula) : Formula :=
  Formula.exists (lobTreeMatrix function formula)

theorem lobTreeBox_closed (function : PRCode) (formula : Formula) :
    (lobTreeBox function formula).Closed := by
  intro replacement
  simp [lobTreeBox, lobTreeMatrix, lobJudgmentTerm,
    Formula.exists, Formula.negate, Formula.substitute,
    Term.substitute, TermArgs.substitute, underBinder,
    compactNumeral_substitute]

theorem lobTreeBox_truth (function : PRCode) (formula : Formula)
    (environment : Nat → Nat) :
    (lobTreeBox function formula).TrueIn environment ↔
      ∃ proofCode, function.eval [proofCode, function.code] =
        cantorPair 0 formula.code + 1 := by
  rw [lobTreeBox, Formula.trueIn_exists]
  simp only [lobTreeMatrix, lobJudgmentTerm, Formula.TrueIn,
    Term.value, TermArgs.value, bind, compactNumeral_value]

theorem lobTree_hbl3_if_numeric (functionCode leafCode ruleCode : PRCode)
    (shape : functionCode = lobTreeFunctionCode leafCode ruleCode)
    (formula : Formula)
    (computed : Provable (.equal
      (.call ruleCode (.cons (numeral 2)
        (.cons (lobJudgmentTerm formula)
        (.cons (lobJudgmentTerm formula)
        (.cons (compactNumeral functionCode.code) .nil)))))
      (lobJudgmentTerm (lobTreeBox functionCode formula)))) :
    Provable (.implies
      (lobTreeBox functionCode formula)
      (lobTreeBox functionCode (lobTreeBox functionCode formula))) := by
  let input := lobTreeMatrix functionCode formula
  let output := lobTreeMatrix functionCode (lobTreeBox functionCode formula)
  let witness := lobNodeTerm (numeral 2) (.bound 0) (.bound 0)
  have treeResult := lobNode_two_under leafCode ruleCode
    (numeral 2) (.bound 0) (.bound 0) (compactNumeral functionCode.code)
    (lobJudgmentTerm formula) (lobJudgmentTerm formula)
    (lobJudgmentTerm (lobTreeBox functionCode formula)) computed
  have two : Provable (.implies
      (.equal (.call functionCode
        (.cons (.bound 0) (.cons (compactNumeral functionCode.code) .nil)))
        (lobJudgmentTerm formula))
      (.implies
        (.equal (.call functionCode
          (.cons (.bound 0) (.cons (compactNumeral functionCode.code) .nil)))
          (lobJudgmentTerm formula))
        (.equal (.call functionCode
          (.cons (lobNodeTerm (numeral 2) (.bound 0) (.bound 0))
            (.cons (compactNumeral functionCode.code) .nil)))
          (lobJudgmentTerm (lobTreeBox functionCode formula))))) := by
    simpa only [← shape] using treeResult
  have contracted : Provable (.implies input
      (.equal (.call functionCode (.cons witness
        (.cons (compactNumeral functionCode.code) .nil)))
        (lobJudgmentTerm (lobTreeBox functionCode formula)))) := by
    simpa only [input, lobTreeMatrix] using
      (provable_under (provable_identity input) two)
  have step : Provable (.implies input (output.instantiate witness)) := by
    simpa [output, lobTreeMatrix, lobJudgmentTerm, Formula.instantiate,
      Formula.substitute, Term.substitute, TermArgs.substitute,
      atZero, compactNumeral_substitute] using contracted
  have closed : (Formula.exists output).Closed := by
    simpa [output, lobTreeBox] using
      (lobTreeBox_closed functionCode (lobTreeBox functionCode formula))
  change Provable (.implies (Formula.exists input) (Formula.exists output))
  exact provable_exists_transport input output witness closed
    (provable_universal step)

theorem lobTree_hbl2_if_numeric (functionCode leafCode ruleCode : PRCode)
    (shape : functionCode = lobTreeFunctionCode leafCode ruleCode)
    (premise conclusion : Formula)
    (computed : Provable (.equal
      (.call ruleCode (.cons .zero
        (.cons (lobJudgmentTerm (.implies premise conclusion))
        (.cons (lobJudgmentTerm premise)
        (.cons (compactNumeral functionCode.code) .nil)))))
      (lobJudgmentTerm conclusion))) :
    Provable (.implies
      (lobTreeBox functionCode (.implies premise conclusion))
      (.implies (lobTreeBox functionCode premise)
        (lobTreeBox functionCode conclusion))) := by
  let input := lobTreeMatrix functionCode (.implies premise conclusion)
  let second := lobTreeMatrix functionCode premise
  let output := lobTreeMatrix functionCode conclusion
  let witness := lobNodeTerm .zero (.bound 1) (.bound 0)
  have treeResult := lobNode_two_under leafCode ruleCode .zero
    (.bound 1) (.bound 0) (compactNumeral functionCode.code)
    (lobJudgmentTerm (.implies premise conclusion))
    (lobJudgmentTerm premise) (lobJudgmentTerm conclusion) computed
  have two : Provable (.implies
      (.equal (.call functionCode
        (.cons (.bound 1) (.cons (compactNumeral functionCode.code) .nil)))
        (lobJudgmentTerm (.implies premise conclusion)))
      (.implies
        (.equal (.call functionCode
          (.cons (.bound 0) (.cons (compactNumeral functionCode.code) .nil)))
          (lobJudgmentTerm premise))
        (.equal (.call functionCode
          (.cons (lobNodeTerm .zero (.bound 1) (.bound 0))
            (.cons (compactNumeral functionCode.code) .nil)))
          (lobJudgmentTerm conclusion)))) := by
    simpa only [← shape] using treeResult
  have step : Provable (.implies input.shift
      (.implies second (output.instantiate witness))) := by
    simpa [input, second, output, witness, lobTreeMatrix, lobJudgmentTerm,
      Formula.shift, Formula.instantiate, Formula.substitute,
      Term.substitute, TermArgs.substitute, underBinder, atZero,
      compactNumeral_substitute] using two
  have nested : Provable (.implies input
      (.universal (.implies second (output.instantiate witness)))) :=
    provable_universal_under_shift input
      (.implies second (output.instantiate witness))
      (provable_universal step)
  have secondClosed : (Formula.exists second).Closed := by
    simpa [second, lobTreeBox] using
      (lobTreeBox_closed functionCode premise)
  have outputClosed : (Formula.exists output).Closed := by
    simpa [output, lobTreeBox] using
      (lobTreeBox_closed functionCode conclusion)
  change Provable (.implies (Formula.exists input)
    (.implies (Formula.exists second) (Formula.exists output)))
  exact provable_exists_two_transport input second output witness
    secondClosed outputClosed (provable_universal nested)

end Kafes.Aritmetik
