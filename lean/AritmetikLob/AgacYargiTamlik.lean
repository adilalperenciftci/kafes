import AritmetikLob.AgacTamlik

namespace Kafes.Aritmetik

def lobDataTree (raw : Nat) : Nat :=
  lobNodeNumber (raw + 32) 0 0

theorem lobTree_data_eval (leafCode : PRCode) (raw : Nat) :
    (lobTreeFunctionCode leafCode lobRuleProgram).eval
      [lobDataTree raw, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
        lobDataCode raw + 1 := by
  change (lobValueCode (lobTreeStepCode leafCode lobRuleProgram)).eval
    [lobNodeNumber (raw + 32) 0 0,
      (lobTreeFunctionCode leafCode lobRuleProgram).code] =
        lobDataCode raw + 1
  rw [lobTreeValueCode_node_eval]
  change lobRuleProgram.eval
    [raw + 32,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [0, (lobTreeFunctionCode leafCode lobRuleProgram).code],
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [0, (lobTreeFunctionCode leafCode lobRuleProgram).code],
      (lobTreeFunctionCode leafCode lobRuleProgram).code] =
        lobDataCode raw + 1
  rw [lobRuleProgram_eval, lobRule_data]

theorem lobTree_rule_eval (leafCode : PRCode)
    (tag firstChild secondChild firstValue secondValue result : Nat)
    (firstAccepted :
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [firstChild, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          firstValue)
    (secondAccepted :
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [secondChild, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          secondValue)
    (ruleAccepted : lobRule tag firstValue secondValue
      (lobTreeFunctionCode leafCode lobRuleProgram).code = result) :
    (lobTreeFunctionCode leafCode lobRuleProgram).eval
      [lobNodeNumber tag firstChild secondChild,
        (lobTreeFunctionCode leafCode lobRuleProgram).code] = result := by
  change (lobValueCode (lobTreeStepCode leafCode lobRuleProgram)).eval
    [lobNodeNumber tag firstChild secondChild,
      (lobTreeFunctionCode leafCode lobRuleProgram).code] = result
  rw [lobTreeValueCode_node_eval]
  change lobRuleProgram.eval
    [tag,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [firstChild, (lobTreeFunctionCode leafCode lobRuleProgram).code],
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [secondChild, (lobTreeFunctionCode leafCode lobRuleProgram).code],
      (lobTreeFunctionCode leafCode lobRuleProgram).code] = result
  rw [firstAccepted, secondAccepted, lobRuleProgram_eval]
  exact ruleAccepted

theorem lobTree_unary_eval (leafCode : PRCode)
    (tag firstValue result : Nat)
    (firstAccepted : ∃ firstChild,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [firstChild, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          firstValue)
    (ruleAccepted : ∀ secondValue,
      lobRule tag firstValue secondValue
        (lobTreeFunctionCode leafCode lobRuleProgram).code = result) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] = result := by
  obtain ⟨firstChild, firstEval⟩ := firstAccepted
  let secondValue := (lobTreeFunctionCode leafCode lobRuleProgram).eval
    [0, (lobTreeFunctionCode leafCode lobRuleProgram).code]
  refine ⟨lobNodeNumber tag firstChild 0, ?_⟩
  exact lobTree_rule_eval leafCode tag firstChild 0
    firstValue secondValue result firstEval rfl (ruleAccepted secondValue)

theorem lobTree_binary_eval (leafCode : PRCode)
    (tag firstValue secondValue result : Nat)
    (firstAccepted : ∃ firstChild,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [firstChild, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          firstValue)
    (secondAccepted : ∃ secondChild,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [secondChild, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          secondValue)
    (ruleAccepted : lobRule tag firstValue secondValue
      (lobTreeFunctionCode leafCode lobRuleProgram).code = result) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] = result := by
  obtain ⟨firstChild, firstEval⟩ := firstAccepted
  obtain ⟨secondChild, secondEval⟩ := secondAccepted
  exact ⟨lobNodeNumber tag firstChild secondChild,
    lobTree_rule_eval leafCode tag firstChild secondChild
      firstValue secondValue result firstEval secondEval ruleAccepted⟩

theorem lobTree_composition_eval (leafCode : PRCode)
    (arguments : TermArgs) (functions : PRArgs) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobCompositionCode (cantorEncode arguments)
            (cantorEncode functions)
            (cantorEncode (functions.composed arguments)) + 1 := by
  match functions with
  | .nil =>
      let secondValue := (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [0, (lobTreeFunctionCode leafCode lobRuleProgram).code]
      refine ⟨lobNodeNumber 3 (lobDataTree (cantorEncode arguments)) 0, ?_⟩
      exact lobTree_rule_eval leafCode 3
        (lobDataTree (cantorEncode arguments)) 0
        (lobDataCode (cantorEncode arguments) + 1) secondValue
        (lobCompositionCode (cantorEncode arguments) 0 0 + 1)
        (lobTree_data_eval leafCode (cantorEncode arguments)) rfl
        (lobRule_composition_nil_complete arguments secondValue
          (lobTreeFunctionCode leafCode lobRuleProgram).code)
  | .cons function functions =>
      obtain ⟨firstChild, firstAccepted⟩ :=
        lobTree_composition_eval leafCode arguments functions
      refine ⟨lobNodeNumber 4 firstChild
        (lobDataTree (cantorEncode function)), ?_⟩
      exact lobTree_rule_eval leafCode 4 firstChild
        (lobDataTree (cantorEncode function))
        (lobCompositionCode (cantorEncode arguments)
          (cantorEncode functions)
          (cantorEncode (functions.composed arguments)) + 1)
        (lobDataCode (cantorEncode function) + 1)
        (lobCompositionCode (cantorEncode arguments)
          (cantorEncode (PRArgs.cons function functions))
          (cantorEncode ((PRArgs.cons function functions).composed arguments)) + 1)
        firstAccepted (lobTree_data_eval leafCode (cantorEncode function))
        (lobRule_composition_cons_complete arguments functions function
          (lobTreeFunctionCode leafCode lobRuleProgram).code)
termination_by functions.length
decreasing_by simp [PRArgs.length]

theorem lobTree_composition_axiom_of_rule (leafCode : PRCode)
    (tag : Nat) (outer : PRCode) (functions : PRArgs) (arity : Nat)
    (arguments : TermArgs)
    (ruleAccepted : lobRule tag
      (lobCompositionCode (cantorEncode arguments)
        (cantorEncode functions)
        (cantorEncode (functions.composed arguments)) + 1)
      (lobDataCode (cantorPair (cantorEncode outer) arity) + 1)
      (lobTreeFunctionCode leafCode lobRuleProgram).code =
        lobTheoremCode
          (AxiomCode.primitiveComposition outer functions arity arguments).formula.code + 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode
            (AxiomCode.primitiveComposition outer functions arity arguments).formula.code + 1 := by
  obtain ⟨firstChild, firstAccepted⟩ :=
    lobTree_composition_eval leafCode arguments functions
  refine ⟨lobNodeNumber tag firstChild
    (lobDataTree (cantorPair (cantorEncode outer) arity)), ?_⟩
  exact lobTree_rule_eval leafCode tag firstChild
    (lobDataTree (cantorPair (cantorEncode outer) arity))
    (lobCompositionCode (cantorEncode arguments)
      (cantorEncode functions)
      (cantorEncode (functions.composed arguments)) + 1)
    (lobDataCode (cantorPair (cantorEncode outer) arity) + 1)
    (lobTheoremCode
      (AxiomCode.primitiveComposition outer functions arity arguments).formula.code + 1)
    firstAccepted
    (lobTree_data_eval leafCode (cantorPair (cantorEncode outer) arity))
    ruleAccepted

theorem lobTree_composition_axiom_eval (leafCode : PRCode)
    (outer : PRCode) (functions : PRArgs) (arity : Nat)
    (arguments : TermArgs) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode
            (AxiomCode.primitiveComposition outer functions arity arguments).formula.code + 1 :=
  lobTree_composition_axiom_of_rule leafCode 5 outer functions arity arguments
    (lobRule_composition_axiom_complete arguments functions outer arity
      (lobTreeFunctionCode leafCode lobRuleProgram).code)

theorem lobTree_shift_eval (leafCode : PRCode)
    (cutoff : Nat) (term : Term) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobShiftCode cutoff term.cantorCode
            (cantorTermShiftAt cutoff term).cantorCode + 1 := by
  let secondValue := (lobTreeFunctionCode leafCode lobRuleProgram).eval
    [0, (lobTreeFunctionCode leafCode lobRuleProgram).code]
  refine ⟨lobNodeNumber 6
    (lobDataTree (cantorPair cutoff term.cantorCode)) 0, ?_⟩
  exact lobTree_rule_eval leafCode 6
    (lobDataTree (cantorPair cutoff term.cantorCode)) 0
    (lobDataCode (cantorPair cutoff term.cantorCode) + 1) secondValue
    (lobShiftCode cutoff term.cantorCode
      (cantorTermShiftAt cutoff term).cantorCode + 1)
    (lobTree_data_eval leafCode (cantorPair cutoff term.cantorCode)) rfl
    (lobRule_shift_complete cutoff term secondValue
      (lobTreeFunctionCode leafCode lobRuleProgram).code)

theorem lobTree_nullarySubstitution_eval (leafCode : PRCode)
    (sort tag mode depth : Nat) (term : Term)
    (ruleComplete : ∀ secondValue,
      lobRule tag
          (lobDataCode
            (cantorPair mode (cantorPair depth term.cantorCode)) + 1)
          secondValue (lobTreeFunctionCode leafCode lobRuleProgram).code =
        lobSubstitutionCode sort mode depth term.cantorCode 0 0 + 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode sort mode depth term.cantorCode 0 0 + 1 :=
  lobTree_unary_eval leafCode tag _ _
    ⟨lobDataTree (cantorPair mode (cantorPair depth term.cantorCode)),
      lobTree_data_eval leafCode
        (cantorPair mode (cantorPair depth term.cantorCode))⟩
    ruleComplete

theorem lobTree_zero_substitution_eval (leafCode : PRCode)
    (mode depth : Nat) (term : Term) (validMode : mode ≤ 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 1 mode depth term.cantorCode 0 0 + 1 :=
  lobTree_nullarySubstitution_eval leafCode 1 8 mode depth term
    (fun secondValue =>
      lobRule_zero_complete mode depth term validMode secondValue _)

theorem lobTree_nil_substitution_eval (leafCode : PRCode)
    (mode depth : Nat) (term : Term) (validMode : mode ≤ 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 2 mode depth term.cantorCode 0 0 + 1 :=
  lobTree_nullarySubstitution_eval leafCode 2 13 mode depth term
    (fun secondValue =>
      lobRule_nil_complete mode depth term validMode secondValue _)

theorem lobTree_bottom_substitution_eval (leafCode : PRCode)
    (mode depth : Nat) (term : Term) (validMode : mode ≤ 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 0 mode depth term.cantorCode 0 0 + 1 :=
  lobTree_nullarySubstitution_eval leafCode 0 15 mode depth term
    (fun secondValue =>
      lobRule_bottom_complete mode depth term validMode secondValue _)

theorem lobTree_bound_substitution_eval (leafCode : PRCode)
    (mode depth : Nat) (term : Term) (validMode : mode ≤ 1) (index : Nat) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 1 mode depth term.cantorCode
            (Term.bound index).cantorCode
            (lobSubstitutionReplacement mode depth term index).cantorCode + 1 :=
  lobTree_unary_eval leafCode 7 _ _
    ⟨lobDataTree (lobEdgeData 1 mode depth term.cantorCode
        (Term.bound index).cantorCode),
      lobTree_data_eval leafCode (lobEdgeData 1 mode depth term.cantorCode
        (Term.bound index).cantorCode)⟩
    (fun secondValue =>
      lobRule_edge_bound_complete mode depth term index validMode secondValue _)

theorem lobTree_call_substitution_eval (leafCode : PRCode)
    (mode depth : Nat) (term : Term) (function : PRCode)
    (source target : TermArgs)
    (argumentsAccepted : ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 2 mode depth term.cantorCode
            (cantorEncode source) (cantorEncode target) + 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 1 mode depth term.cantorCode
            (Term.call function source).cantorCode
            (Term.call function target).cantorCode + 1 :=
  lobTree_binary_eval leafCode 12 _ _ _ argumentsAccepted
    ⟨lobDataTree (cantorEncode function),
      lobTree_data_eval leafCode (cantorEncode function)⟩
    (lobRule_call_complete mode depth term function source target _)

theorem lobTree_quantifier_substitution_eval (leafCode : PRCode)
    (mode depth : Nat) (term : Term) (source target : Formula)
    (bodyAccepted : ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 0 mode (depth + 1) term.shift.cantorCode
            source.cantorCode target.cantorCode + 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 0 mode depth term.cantorCode
            (Formula.universal source).cantorCode
            (Formula.universal target).cantorCode + 1 := by
  have shifted : ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobShiftCode 0 term.cantorCode term.shift.cantorCode + 1 := by
    simpa only [cantorTermShiftAt_zero] using
      lobTree_shift_eval leafCode 0 term
  exact lobTree_binary_eval leafCode 18 _ _ _ bodyAccepted shifted
    (lobRule_quantifier_complete mode depth term source target _)

theorem lobTree_binarySubstitution_eval (leafCode : PRCode)
    (tag mode depth : Nat) (term : Term)
    (firstSource firstTarget secondSource secondTarget : Nat)
    (high : 7 < tag)
    (validKind : 1 ≤ lobBinaryTagKind tag ∧ lobBinaryTagKind tag ≤ 5)
    (firstAccepted : ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode (lobBinaryFirstSort (lobBinaryTagKind tag))
            mode depth term.cantorCode firstSource firstTarget + 1)
    (secondAccepted : ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode (lobBinarySecondSort (lobBinaryTagKind tag))
            mode depth term.cantorCode secondSource secondTarget + 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode (lobBinaryOutputSort (lobBinaryTagKind tag))
            mode depth term.cantorCode
            (lobBinaryConstructorCode (lobBinaryTagKind tag)
              firstSource secondSource)
            (lobBinaryConstructorCode (lobBinaryTagKind tag)
              firstTarget secondTarget) + 1 :=
  lobTree_binary_eval leafCode tag _ _ _ firstAccepted secondAccepted
    (lobRule_binary_complete tag mode depth term
      firstSource firstTarget secondSource secondTarget _ high validKind)

mutual
theorem lobTree_term_substitution_eval (leafCode : PRCode)
    (mode depth : Nat) (term : Term) (validMode : mode ≤ 1)
    (source : Term) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 1 mode depth term.cantorCode source.cantorCode
            (source.substitute (lobSubstitutionReplacement mode depth term)).cantorCode + 1 := by
  cases source with
  | bound index =>
      exact lobTree_bound_substitution_eval leafCode mode depth term validMode index
  | zero =>
      exact lobTree_zero_substitution_eval leafCode mode depth term validMode
  | successor source =>
      have child := lobTree_term_substitution_eval leafCode mode depth term validMode source
      simpa only [Term.substitute] using
        (lobTree_binary_eval leafCode 9 _ _ _ child child
          (lobRule_successor_complete mode depth term source
            (source.substitute (lobSubstitutionReplacement mode depth term)) _))
  | add first second =>
      simpa [Term.substitute, lobBinaryTagKind, lobBinaryFirstSort,
        lobBinarySecondSort, lobBinaryOutputSort, lobBinaryConstructorCode_add] using
        (lobTree_binarySubstitution_eval leafCode 10 mode depth term
          first.cantorCode
          (first.substitute (lobSubstitutionReplacement mode depth term)).cantorCode
          second.cantorCode
          (second.substitute (lobSubstitutionReplacement mode depth term)).cantorCode
          (by decide) (by decide)
          (lobTree_term_substitution_eval leafCode mode depth term validMode first)
          (lobTree_term_substitution_eval leafCode mode depth term validMode second))
  | multiply first second =>
      simpa [Term.substitute, lobBinaryTagKind, lobBinaryFirstSort,
        lobBinarySecondSort, lobBinaryOutputSort, lobBinaryConstructorCode_multiply] using
        (lobTree_binarySubstitution_eval leafCode 11 mode depth term
          first.cantorCode
          (first.substitute (lobSubstitutionReplacement mode depth term)).cantorCode
          second.cantorCode
          (second.substitute (lobSubstitutionReplacement mode depth term)).cantorCode
          (by decide) (by decide)
          (lobTree_term_substitution_eval leafCode mode depth term validMode first)
          (lobTree_term_substitution_eval leafCode mode depth term validMode second))
  | call function arguments =>
      simpa only [Term.substitute] using
        (lobTree_call_substitution_eval leafCode mode depth term function
          arguments
          (arguments.substitute (lobSubstitutionReplacement mode depth term))
          (lobTree_arguments_substitution_eval leafCode mode depth term validMode arguments))

theorem lobTree_arguments_substitution_eval (leafCode : PRCode)
    (mode depth : Nat) (term : Term) (validMode : mode ≤ 1)
    (source : TermArgs) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 2 mode depth term.cantorCode
            (cantorEncode source)
            (cantorEncode (source.substitute
              (lobSubstitutionReplacement mode depth term))) + 1 := by
  cases source with
  | nil =>
      exact lobTree_nil_substitution_eval leafCode mode depth term validMode
  | cons head tail =>
      simpa [TermArgs.substitute, lobBinaryTagKind, lobBinaryFirstSort,
        lobBinarySecondSort, lobBinaryOutputSort, lobBinaryConstructorCode_cons] using
        (lobTree_binarySubstitution_eval leafCode 14 mode depth term
          head.cantorCode
          (head.substitute (lobSubstitutionReplacement mode depth term)).cantorCode
          (cantorEncode tail)
          (cantorEncode (tail.substitute
            (lobSubstitutionReplacement mode depth term)))
          (by decide) (by decide)
          (lobTree_term_substitution_eval leafCode mode depth term validMode head)
          (lobTree_arguments_substitution_eval leafCode mode depth term validMode tail))
end

theorem lobTree_formula_substitution_eval (leafCode : PRCode)
    (mode depth : Nat) (term : Term) (validMode : mode ≤ 1)
    (source : Formula) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 0 mode depth term.cantorCode source.cantorCode
            (source.substitute (lobSubstitutionReplacement mode depth term)).cantorCode + 1 := by
  induction source generalizing depth term with
  | equal first second =>
      simpa [Formula.substitute, lobBinaryTagKind, lobBinaryFirstSort,
        lobBinarySecondSort, lobBinaryOutputSort, lobBinaryConstructorCode_equal] using
        (lobTree_binarySubstitution_eval leafCode 16 mode depth term
          first.cantorCode
          (first.substitute (lobSubstitutionReplacement mode depth term)).cantorCode
          second.cantorCode
          (second.substitute (lobSubstitutionReplacement mode depth term)).cantorCode
          (by decide) (by decide)
          (lobTree_term_substitution_eval leafCode mode depth term validMode first)
          (lobTree_term_substitution_eval leafCode mode depth term validMode second))
  | bottom =>
      exact lobTree_bottom_substitution_eval leafCode mode depth term validMode
  | implies first second firstIH secondIH =>
      simpa [Formula.substitute, lobBinaryTagKind, lobBinaryFirstSort,
        lobBinarySecondSort, lobBinaryOutputSort, lobBinaryConstructorCode_implies] using
        (lobTree_binarySubstitution_eval leafCode 17 mode depth term
          first.cantorCode
          (first.substitute (lobSubstitutionReplacement mode depth term)).cantorCode
          second.cantorCode
          (second.substitute (lobSubstitutionReplacement mode depth term)).cantorCode
          (by decide) (by decide)
          (firstIH depth term) (secondIH depth term))
  | universal body bodyIH =>
      simpa only [Formula.substitute, lobSubstitutionReplacement_underBinder] using
        (lobTree_quantifier_substitution_eval leafCode mode depth term body
          (body.substitute
            (lobSubstitutionReplacement mode (depth + 1) term.shift))
          (bodyIH (depth + 1) term.shift))

theorem lobTree_universalEliminate_of_substitution (leafCode : PRCode)
    (source : Formula) (term : Term)
    (substituted : ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 0 0 0 term.cantorCode source.cantorCode
            (source.instantiate term).cantorCode + 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode
            (AxiomCode.universalEliminate source term).formula.code + 1 :=
  lobTree_unary_eval leafCode 19 _ _ substituted
    (fun secondValue =>
      lobRule_universalEliminate_complete source term secondValue _)

theorem lobTree_universalEliminate_eval (leafCode : PRCode)
    (source : Formula) (term : Term) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode
            (AxiomCode.universalEliminate source term).formula.code + 1 := by
  apply lobTree_universalEliminate_of_substitution leafCode source term
  simpa only [Formula.instantiate, lobSubstitutionReplacement_instantiate] using
    lobTree_formula_substitution_eval leafCode 0 0 term (by decide) source

theorem lobTree_equalitySubstitution_of_rule (leafCode : PRCode)
    (tag : Nat) (body : Formula) (first second : Term)
    (ruleAccepted : lobRule tag
      (lobSubstitutionCode 0 0 0 first.cantorCode body.cantorCode
        (body.instantiate first).cantorCode + 1)
      (lobSubstitutionCode 0 0 0 second.cantorCode body.cantorCode
        (body.instantiate second).cantorCode + 1)
      (lobTreeFunctionCode leafCode lobRuleProgram).code =
        lobTheoremCode
          (AxiomCode.equalitySubstitution body first second).formula.code + 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode
            (AxiomCode.equalitySubstitution body first second).formula.code + 1 := by
  have firstAccepted : ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 0 0 0 first.cantorCode body.cantorCode
            (body.instantiate first).cantorCode + 1 := by
    simpa only [Formula.instantiate, lobSubstitutionReplacement_instantiate] using
      lobTree_formula_substitution_eval leafCode 0 0 first (by decide) body
  have secondAccepted : ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 0 0 0 second.cantorCode body.cantorCode
            (body.instantiate second).cantorCode + 1 := by
    simpa only [Formula.instantiate, lobSubstitutionReplacement_instantiate] using
      lobTree_formula_substitution_eval leafCode 0 0 second (by decide) body
  exact lobTree_binary_eval leafCode tag _ _ _
    firstAccepted secondAccepted ruleAccepted

theorem lobTree_induction_of_rule (leafCode : PRCode)
    (tag : Nat) (body : Formula)
    (ruleAccepted : lobRule tag
      (lobSubstitutionCode 0 0 0 Term.zero.cantorCode body.cantorCode
        (body.instantiate .zero).cantorCode + 1)
      (lobSubstitutionCode 0 1 0
        (Term.successor (.bound 0)).cantorCode body.cantorCode
        (body.substitute atSuccessor).cantorCode + 1)
      (lobTreeFunctionCode leafCode lobRuleProgram).code =
        lobTheoremCode (AxiomCode.induction body).formula.code + 1) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode (AxiomCode.induction body).formula.code + 1 := by
  have baseAccepted : ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 0 0 0 Term.zero.cantorCode body.cantorCode
            (body.instantiate .zero).cantorCode + 1 := by
    simpa only [Formula.instantiate, lobSubstitutionReplacement_instantiate] using
      lobTree_formula_substitution_eval leafCode 0 0 .zero (by decide) body
  have stepAccepted : ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobSubstitutionCode 0 1 0
            (Term.successor (.bound 0)).cantorCode body.cantorCode
            (body.substitute atSuccessor).cantorCode + 1 := by
    simpa only [lobSubstitutionReplacement_induction] using
      lobTree_formula_substitution_eval leafCode 1 0
        (.successor (.bound 0)) (by decide) body
  exact lobTree_binary_eval leafCode tag _ _ _
    baseAccepted stepAccepted ruleAccepted

theorem lobTree_equalitySubstitution_eval (leafCode : PRCode)
    (body : Formula) (first second : Term) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode
            (AxiomCode.equalitySubstitution body first second).formula.code + 1 :=
  lobTree_equalitySubstitution_of_rule leafCode 20 body first second
    (lobRule_equality_complete body first second
      (lobTreeFunctionCode leafCode lobRuleProgram).code)

theorem lobTree_induction_eval (leafCode : PRCode) (body : Formula) :
    ∃ proofCode,
      (lobTreeFunctionCode leafCode lobRuleProgram).eval
        [proofCode, (lobTreeFunctionCode leafCode lobRuleProgram).code] =
          lobTheoremCode (AxiomCode.induction body).formula.code + 1 :=
  lobTree_induction_of_rule leafCode 21 body
    (lobRule_induction_complete body
      (lobTreeFunctionCode leafCode lobRuleProgram).code)

end Kafes.Aritmetik
