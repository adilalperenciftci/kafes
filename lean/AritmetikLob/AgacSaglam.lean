import AritmetikLob.AgacAdim

namespace Kafes.Aritmetik

def lobTreeFunctionCode (leafCode ruleCode : PRCode) : PRCode :=
  lobValueCode (lobTreeStepCode leafCode ruleCode)

def lobJudgmentSound (value : Nat) : Prop :=
  value = 0 ∨ ∃ formula : Formula,
    value = cantorPair 0 formula.code + 1 ∧ Provable formula

theorem lobJudgmentSound_zero : lobJudgmentSound 0 := Or.inl rfl

theorem lobJudgmentSound_provable (value : Nat) (formula : Formula)
    (sound : lobJudgmentSound value)
    (accepted : value = cantorPair 0 formula.code + 1) : Provable formula := by
  rcases sound with invalid | ⟨proved, provedCode, proof⟩
  · omega
  · have samePair : cantorPair 0 proved.code = cantorPair 0 formula.code := by
      omega
    have sameCode : proved.code = formula.code := by
      have separated := congrArg cantorRight samePair
      simpa only [cantorRight_pair] using separated
    have sameFormula := Formula.code_injective sameCode
    cases sameFormula
    exact proof

theorem lobTreeSound_of_rules_for (property : Nat → Prop)
    (leafCode ruleCode : PRCode)
    (leafSound : ∀ leaf, property (leafCode.eval [leaf]))
    (ruleSound : ∀ ruleIndex firstChild secondChild,
      property ((lobTreeFunctionCode leafCode ruleCode).eval
        [firstChild, (lobTreeFunctionCode leafCode ruleCode).code]) →
      property ((lobTreeFunctionCode leafCode ruleCode).eval
        [secondChild, (lobTreeFunctionCode leafCode ruleCode).code]) →
      property (ruleCode.eval
        [ruleIndex,
          (lobTreeFunctionCode leafCode ruleCode).eval
            [firstChild, (lobTreeFunctionCode leafCode ruleCode).code],
          (lobTreeFunctionCode leafCode ruleCode).eval
            [secondChild, (lobTreeFunctionCode leafCode ruleCode).code],
          (lobTreeFunctionCode leafCode ruleCode).code])) :
    ∀ proofCode,
      property ((lobTreeFunctionCode leafCode ruleCode).eval
        [proofCode, (lobTreeFunctionCode leafCode ruleCode).code]) := by
  intro proofCode
  induction proofCode using Nat.strong_induction_on with
  | ind proofCode hypothesis =>
      by_cases isLeaf : cantorLeft proofCode = 0
      · have shape : proofCode = cantorPair 0 (cantorRight proofCode) := by
          calc
            proofCode = cantorPair (cantorLeft proofCode)
                (cantorRight proofCode) := (cantorPair_left_right proofCode).symm
            _ = cantorPair 0 (cantorRight proofCode) := by rw [isLeaf]
        rw [shape]
        simpa only [lobTreeFunctionCode, lobTreeValueCode_leaf_eval] using
          (leafSound (cantorRight proofCode))
      · let ruleIndex := cantorLeft proofCode - 1
        let firstChild := cantorLeft (cantorRight proofCode)
        let secondChild := cantorRight (cantorRight proofCode)
        have positive : cantorLeft proofCode = ruleIndex + 1 := by
          dsimp [ruleIndex]
          omega
        have children : cantorPair firstChild secondChild =
            cantorRight proofCode :=
          cantorPair_left_right (cantorRight proofCode)
        have shape : proofCode =
            lobNodeNumber ruleIndex firstChild secondChild := by
          calc
            proofCode = cantorPair (cantorLeft proofCode)
                (cantorRight proofCode) := (cantorPair_left_right proofCode).symm
            _ = lobNodeNumber ruleIndex firstChild secondChild := by
              simp [lobNodeNumber, ← positive, children]
        have bounds := lobNode_children_lt ruleIndex firstChild secondChild
        have leftBound : firstChild < proofCode := by
          rw [shape]
          exact bounds.1
        have rightBound : secondChild < proofCode := by
          rw [shape]
          exact bounds.2
        rw [shape]
        simpa only [lobTreeFunctionCode, lobTreeValueCode_node_eval] using
          (ruleSound ruleIndex firstChild secondChild
            (hypothesis firstChild leftBound)
            (hypothesis secondChild rightBound))

theorem lobTreeSound_of_rules (leafCode ruleCode : PRCode)
    (leafSound : ∀ leaf, lobJudgmentSound (leafCode.eval [leaf]))
    (ruleSound : ∀ ruleIndex firstChild secondChild,
      lobJudgmentSound ((lobTreeFunctionCode leafCode ruleCode).eval
        [firstChild, (lobTreeFunctionCode leafCode ruleCode).code]) →
      lobJudgmentSound ((lobTreeFunctionCode leafCode ruleCode).eval
        [secondChild, (lobTreeFunctionCode leafCode ruleCode).code]) →
      lobJudgmentSound (ruleCode.eval
        [ruleIndex,
          (lobTreeFunctionCode leafCode ruleCode).eval
            [firstChild, (lobTreeFunctionCode leafCode ruleCode).code],
          (lobTreeFunctionCode leafCode ruleCode).eval
            [secondChild, (lobTreeFunctionCode leafCode ruleCode).code],
          (lobTreeFunctionCode leafCode ruleCode).code])) :
    ∀ proofCode,
      lobJudgmentSound ((lobTreeFunctionCode leafCode ruleCode).eval
        [proofCode, (lobTreeFunctionCode leafCode ruleCode).code]) :=
  lobTreeSound_of_rules_for lobJudgmentSound leafCode ruleCode leafSound ruleSound

end Kafes.Aritmetik
