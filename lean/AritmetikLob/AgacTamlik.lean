import AritmetikLob.SecilmisHBL

namespace Kafes.Aritmetik

theorem lobTree_mp_eval (leafCode : PRCode) (firstChild secondChild : Nat)
    (premise conclusion : Formula)
    (firstAccepted :
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [firstChild, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode (Formula.implies premise conclusion).code + 1)
    (secondAccepted :
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [secondChild, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode premise.code + 1) :
    (lobTreeFunctionCode leafCode lobRuleProgram).eval
      [lobNodeNumber 0 firstChild secondChild,
        (lobTreeFunctionCode leafCode lobRuleProgram).code] =
      lobTheoremCode conclusion.code + 1 := by
  change (lobValueCode (lobTreeStepCode leafCode lobRuleProgram)).eval
    [lobNodeNumber 0 firstChild secondChild,
      (lobTreeFunctionCode leafCode lobRuleProgram).code] =
      lobTheoremCode conclusion.code + 1
  rw [lobTreeValueCode_node_eval]
  change lobRuleProgram.eval
    [0, (lobTreeFunctionCode leafCode lobRuleProgram).eval
      [firstChild, (lobTreeFunctionCode leafCode lobRuleProgram).code],
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
      [secondChild, (lobTreeFunctionCode leafCode lobRuleProgram).code],
      (lobTreeFunctionCode leafCode lobRuleProgram).code] =
      lobTheoremCode conclusion.code + 1
  rw [firstAccepted, secondAccepted, lobRuleProgram_eval,
    lobRule_mp, lobMPCode_implies]

theorem lobTree_gen_eval (leafCode : PRCode) (child : Nat)
    (formula : Formula)
    (accepted : (lobTreeFunctionCode leafCode lobRuleProgram).eval
      [child, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
        lobTheoremCode formula.code + 1) :
    (lobTreeFunctionCode leafCode lobRuleProgram).eval
      [lobNodeNumber 1 child child,
        (lobTreeFunctionCode leafCode lobRuleProgram).code] =
      lobTheoremCode (Formula.universal formula).code + 1 := by
  change (lobValueCode (lobTreeStepCode leafCode lobRuleProgram)).eval
    [lobNodeNumber 1 child child,
      (lobTreeFunctionCode leafCode lobRuleProgram).code] =
      lobTheoremCode (Formula.universal formula).code + 1
  rw [lobTreeValueCode_node_eval]
  change lobRuleProgram.eval
    [1, (lobTreeFunctionCode leafCode lobRuleProgram).eval
      [child, (lobTreeFunctionCode leafCode lobRuleProgram).code],
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
      [child, (lobTreeFunctionCode leafCode lobRuleProgram).code],
      (lobTreeFunctionCode leafCode lobRuleProgram).code] =
      lobTheoremCode (Formula.universal formula).code + 1
  rw [accepted, lobRuleProgram_eval, lobRule_gen, lobGenCode_universal]

theorem lobTree_complete_of_axiom (leafCode : PRCode)
    (axiomComplete : ∀ axiomCode : AxiomCode,
      ∃ proofCode,
        (lobTreeFunctionCode leafCode lobRuleProgram).eval
          [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
            lobTheoremCode axiomCode.formula.code + 1)
    {formula : Formula} (proved : Provable formula) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode formula.code + 1 := by
  obtain ⟨proof, conclusion⟩ := proved
  induction proof generalizing formula with
  | fromAxiom axiomCode =>
      simp only [Proof.conclusion, Option.some.injEq] at conclusion
      subst formula
      exact axiomComplete axiomCode
  | modusPonens implication premise implicationHypothesis premiseHypothesis =>
      cases firstConclusion : implication.conclusion with
      | none =>
          simp [Proof.conclusion, firstConclusion, concludeImplication] at conclusion
      | some firstFormula =>
        cases secondConclusion : premise.conclusion with
        | none =>
            simp [Proof.conclusion, firstConclusion, secondConclusion,
              concludeImplication] at conclusion
        | some secondFormula =>
          cases firstFormula with
          | bottom =>
              simp [Proof.conclusion, firstConclusion, secondConclusion,
                concludeImplication] at conclusion
          | equal first second =>
              simp [Proof.conclusion, firstConclusion, secondConclusion,
                concludeImplication] at conclusion
          | universal body =>
              simp [Proof.conclusion, firstConclusion, secondConclusion,
                concludeImplication] at conclusion
          | implies expected outcome =>
              by_cases same : expected = secondFormula
              · subst expected
                have matching : outcome = formula := by
                  simpa [Proof.conclusion, firstConclusion, secondConclusion,
                    concludeImplication] using conclusion
                subst formula
                obtain ⟨firstTree, firstAccepted⟩ :=
                  implicationHypothesis firstConclusion
                obtain ⟨secondTree, secondAccepted⟩ :=
                  premiseHypothesis secondConclusion
                exact ⟨lobNodeNumber 0 firstTree secondTree,
                  lobTree_mp_eval leafCode firstTree secondTree
                    secondFormula outcome firstAccepted secondAccepted⟩
              · simp [Proof.conclusion, firstConclusion, secondConclusion,
                  concludeImplication, same] at conclusion
  | universal inner innerHypothesis =>
      cases innerConclusion : inner.conclusion with
      | none => simp [Proof.conclusion, innerConclusion] at conclusion
      | some innerFormula =>
          have matching : Formula.universal innerFormula = formula := by
            simpa [Proof.conclusion, innerConclusion] using conclusion
          subst formula
          obtain ⟨childTree, childAccepted⟩ :=
            innerHypothesis innerConclusion
          exact ⟨lobNodeNumber 1 childTree childTree,
            lobTree_gen_eval leafCode childTree innerFormula childAccepted⟩

theorem lobTree_complete_of_leaf (leafCode : PRCode)
    (leafComplete : ∀ axiomCode : AxiomCode,
      leafCode.eval [axiomCode.code] =
        lobTheoremCode axiomCode.formula.code + 1)
    {formula : Formula} (proved : Provable formula) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode formula.code + 1 := by
  apply lobTree_complete_of_axiom leafCode ?_ proved
  intro axiomCode
  refine ⟨cantorPair 0 axiomCode.code, ?_⟩
  simpa only [lobTreeFunctionCode, lobTreeValueCode_leaf_eval] using
    (leafComplete axiomCode)

theorem lobTree_hbl1_of_axiom (leafCode : PRCode)
    (leafWellFormed : leafCode.WellFormed) (leafUnary : leafCode.arity = 1)
    (axiomComplete : ∀ axiomCode : AxiomCode,
      ∃ proofCode,
        (lobTreeFunctionCode leafCode lobRuleProgram).eval
          [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
            lobTheoremCode axiomCode.formula.code + 1)
    {formula : Formula} (proved : Provable formula) :
    Provable (lobBoxBy (lobTreeFunctionCode leafCode lobRuleProgram) formula) := by
  obtain ⟨proofCode, accepted⟩ :=
    lobTree_complete_of_axiom leafCode axiomComplete proved
  exact lobBoxBy_numeric_witness
    (lobTreeFunctionCode leafCode lobRuleProgram)
    (lobTreeValueCode_wellFormed leafCode lobRuleProgram
      leafWellFormed leafUnary lobRuleProgram_wellFormed
      lobRuleProgram_arity)
    (lobValueCode_arity _) formula proofCode accepted

end Kafes.Aritmetik
