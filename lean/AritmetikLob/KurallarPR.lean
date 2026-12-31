import Aritmetik.KosegenPR
import Aritmetik.Kutu
import Aritmetik.BitKodDonusum
import Aritmetik.CantorIlkel
import Aritmetik.CantorAksiyomTumPR
import Aritmetik.CantorSonucPR
import Aritmetik.CantorAritAksiyomPR
import Aritmetik.CantorIlkelAksiyomPR
import Aritmetik.CantorTerimKaydirPR
import Aritmetik.KodlamaKanonik

namespace Kafes.Aritmetik

def lobTheoremCode (formulaCode : Nat) : Nat :=
  cantorPair 0 formulaCode

def lobSubstitutionCode (sort mode depth term source target : Nat) : Nat :=
  cantorPair 1 (cantorPair sort (cantorPair mode
    (cantorPair depth (cantorPair term (cantorPair source target)))))

def lobShiftCode (depth source target : Nat) : Nat :=
  cantorPair 2 (cantorPair depth (cantorPair source target))

def lobDataCode (raw : Nat) : Nat :=
  cantorPair 3 raw

def lobCompositionCode (arguments functions output : Nat) : Nat :=
  cantorPair 4 (cantorPair arguments (cantorPair functions output))

def lobCompositionCorrect (argumentsCode functionsCode outputCode : Nat) : Prop :=
  ∃ arguments : TermArgs, ∃ functions : PRArgs, ∃ output : TermArgs,
    argumentsCode = cantorEncode arguments ∧
      functionsCode = cantorEncode functions ∧
      outputCode = cantorEncode output ∧
      output = functions.composed arguments

theorem lobCompositionCorrect_code (arguments : TermArgs) (functions : PRArgs) :
    lobCompositionCorrect (cantorEncode arguments) (cantorEncode functions)
      (cantorEncode (functions.composed arguments)) :=
  ⟨arguments, functions, _, rfl, rfl, rfl, rfl⟩

def lobSubstitutionReplacement (mode depth : Nat) (term : Term)
    (index : Nat) : Term :=
  if index < depth then .bound index
  else if index = depth then term
  else if mode = 0 then .bound (index - 1) else .bound index

theorem lobSubstitutionReplacement_instantiate (term : Term) :
    lobSubstitutionReplacement 0 0 term = atZero term := by
  funext index
  cases index <;> simp [lobSubstitutionReplacement, atZero]

theorem lobSubstitutionReplacement_induction :
    lobSubstitutionReplacement 1 0 (.successor (.bound 0)) = atSuccessor := by
  funext index
  cases index <;> simp [lobSubstitutionReplacement, atSuccessor]

theorem lobSubstitutionReplacement_underBinder
    (mode depth : Nat) (term : Term) :
    underBinder (lobSubstitutionReplacement mode depth term) =
      lobSubstitutionReplacement mode (depth + 1) term.shift := by
  funext index
  cases index with
  | zero => simp [underBinder, lobSubstitutionReplacement]
  | succ index =>
      simp only [underBinder]
      unfold lobSubstitutionReplacement
      split_ifs <;> simp [Term.shift, Term.substitute] <;> omega

def lobSubstitutionCorrect
    (sort mode depth termCode sourceCode targetCode : Nat) : Prop :=
  mode ≤ 1 ∧ ∃ term : Term, termCode = term.cantorCode ∧
    ((sort = 0 ∧ ∃ source target : Formula,
        sourceCode = source.cantorCode ∧ targetCode = target.cantorCode ∧
          target = source.substitute (lobSubstitutionReplacement mode depth term)) ∨
     (sort = 1 ∧ ∃ source target : Term,
        sourceCode = source.cantorCode ∧ targetCode = target.cantorCode ∧
          target = source.substitute (lobSubstitutionReplacement mode depth term)) ∨
     (sort = 2 ∧ ∃ source target : TermArgs,
        sourceCode = cantorEncode source ∧ targetCode = cantorEncode target ∧
          target = source.substitute (lobSubstitutionReplacement mode depth term)))

theorem lobSubstitutionCorrect_formula (mode depth : Nat)
    (valid : mode ≤ 1) (term : Term) (source : Formula) :
    lobSubstitutionCorrect 0 mode depth term.cantorCode source.cantorCode
      (source.substitute (lobSubstitutionReplacement mode depth term)).cantorCode := by
  exact ⟨valid, term, rfl, Or.inl ⟨rfl, source, _, rfl, rfl, rfl⟩⟩

theorem lobSubstitutionCorrect_term (mode depth : Nat)
    (valid : mode ≤ 1) (term source : Term) :
    lobSubstitutionCorrect 1 mode depth term.cantorCode source.cantorCode
      (source.substitute (lobSubstitutionReplacement mode depth term)).cantorCode := by
  exact ⟨valid, term, rfl,
    Or.inr (Or.inl ⟨rfl, source, _, rfl, rfl, rfl⟩)⟩

theorem lobSubstitutionCorrect_arguments (mode depth : Nat)
    (valid : mode ≤ 1) (term : Term) (source : TermArgs) :
    lobSubstitutionCorrect 2 mode depth term.cantorCode (cantorEncode source)
      (cantorEncode
        (source.substitute (lobSubstitutionReplacement mode depth term))) := by
  exact ⟨valid, term, rfl,
    Or.inr (Or.inr ⟨rfl, source, _, rfl, rfl, rfl⟩)⟩

theorem lobSubstitutionCorrect_term_parts
    (mode depth : Nat) (term : Term) (sourceCode targetCode : Nat)
    (correct : lobSubstitutionCorrect 1 mode depth term.cantorCode
      sourceCode targetCode) :
    ∃ source target : Term,
      sourceCode = source.cantorCode ∧ targetCode = target.cantorCode ∧
        target = source.substitute
          (lobSubstitutionReplacement mode depth term) := by
  obtain ⟨_, witness, termEq, variants⟩ := correct
  have same : witness = term := by
    apply cantorEncode_injective
    exact termEq.symm
  subst witness
  rcases variants with ⟨wrong, _, _, _, _, _⟩ |
    ⟨_, source, target, sourceEq, targetEq, substitution⟩ |
    ⟨wrong, _, _, _, _, _⟩
  · omega
  · exact ⟨source, target, sourceEq, targetEq, substitution⟩
  · omega

theorem lobSubstitutionCorrect_formula_parts
    (mode depth : Nat) (term : Term) (sourceCode targetCode : Nat)
    (correct : lobSubstitutionCorrect 0 mode depth term.cantorCode
      sourceCode targetCode) :
    ∃ source target : Formula,
      sourceCode = source.cantorCode ∧ targetCode = target.cantorCode ∧
        target = source.substitute
          (lobSubstitutionReplacement mode depth term) := by
  obtain ⟨_, witness, termEq, variants⟩ := correct
  have same : witness = term := by
    apply cantorEncode_injective
    exact termEq.symm
  subst witness
  rcases variants with
    ⟨_, source, target, sourceEq, targetEq, substitution⟩ |
    ⟨wrong, _, _, _, _, _⟩ | ⟨wrong, _, _, _, _, _⟩
  · exact ⟨source, target, sourceEq, targetEq, substitution⟩
  · omega
  · omega

theorem lobSubstitutionCorrect_arguments_parts
    (mode depth : Nat) (term : Term) (sourceCode targetCode : Nat)
    (correct : lobSubstitutionCorrect 2 mode depth term.cantorCode
      sourceCode targetCode) :
    ∃ source target : TermArgs,
      sourceCode = cantorEncode source ∧ targetCode = cantorEncode target ∧
        target = source.substitute
          (lobSubstitutionReplacement mode depth term) := by
  obtain ⟨_, witness, termEq, variants⟩ := correct
  have same : witness = term := by
    apply cantorEncode_injective
    exact termEq.symm
  subst witness
  rcases variants with ⟨wrong, _, _, _, _, _⟩ |
    ⟨wrong, _, _, _, _, _⟩ |
    ⟨_, source, target, sourceEq, targetEq, substitution⟩
  · omega
  · omega
  · exact ⟨source, target, sourceEq, targetEq, substitution⟩

def lobAuxJudgmentSound (value : Nat) : Prop :=
  value = 0 ∨
    (∃ formula : Formula,
      value = lobTheoremCode formula.code + 1 ∧ Provable formula) ∨
    (∃ sort mode depth term source target : Nat,
      value = lobSubstitutionCode sort mode depth term source target + 1 ∧
        lobSubstitutionCorrect sort mode depth term source target) ∨
    (∃ depth source target : Nat,
      value = lobShiftCode depth source target + 1 ∧
        ∃ original : Term, source = original.cantorCode ∧
          target = (cantorTermShiftAt depth original).cantorCode) ∨
    (∃ raw : Nat, value = lobDataCode raw + 1) ∨
    ∃ arguments functions output : Nat,
      value = lobCompositionCode arguments functions output + 1 ∧
        lobCompositionCorrect arguments functions output

theorem lobTheoremCode_type (formulaCode : Nat) :
    cantorLeft (lobTheoremCode formulaCode) = 0 := by
  simp only [lobTheoremCode, cantorLeft_pair]

theorem lobSubstitutionCode_type (sort mode depth term source target : Nat) :
    cantorLeft (lobSubstitutionCode sort mode depth term source target) = 1 := by
  simp only [lobSubstitutionCode, cantorLeft_pair]

theorem lobShiftCode_type (depth source target : Nat) :
    cantorLeft (lobShiftCode depth source target) = 2 := by
  simp only [lobShiftCode, cantorLeft_pair]

theorem lobDataCode_type (raw : Nat) :
    cantorLeft (lobDataCode raw) = 3 := by
  simp only [lobDataCode, cantorLeft_pair]

theorem lobCompositionCode_type (arguments functions output : Nat) :
    cantorLeft (lobCompositionCode arguments functions output) = 4 := by
  simp only [lobCompositionCode, cantorLeft_pair]

theorem lobDataCode_primrec : Primrec lobDataCode :=
  (cantorPair_primrec.comp (Primrec.const 3) Primrec.id).of_eq
    (fun _ => rfl)

theorem lobCompositionCode_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobCompositionCode input.1 input.2.1 input.2.2) := by
  have inside : Primrec (fun input : Nat × Nat × Nat =>
      cantorPair input.2.1 input.2.2) :=
    cantorPair_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  exact (cantorPair_primrec.comp (Primrec.const 4)
    (cantorPair_primrec.comp Primrec.fst inside)).of_eq (fun _ => rfl)

theorem lobSubstitutionCode_primrec :
    Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      lobSubstitutionCode input.1 input.2.1 input.2.2.1
        input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2) := by
  have sort : Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      input.1) := Primrec.fst
  have mode : Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      input.2.1) := Primrec.fst.comp Primrec.snd
  have depth : Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      input.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have term : Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      input.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd))
  have source : Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      input.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have target : Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      input.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have result : Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      cantorPair input.2.2.2.2.1 input.2.2.2.2.2) :=
    cantorPair_primrec.comp source target
  have termResult : Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      cantorPair input.2.2.2.1
        (cantorPair input.2.2.2.2.1 input.2.2.2.2.2)) :=
    cantorPair_primrec.comp term result
  have depthResult : Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      cantorPair input.2.2.1
        (cantorPair input.2.2.2.1
          (cantorPair input.2.2.2.2.1 input.2.2.2.2.2))) :=
    cantorPair_primrec.comp depth termResult
  have modeResult : Primrec (fun input : Nat × Nat × Nat × Nat × Nat × Nat =>
      cantorPair input.2.1
        (cantorPair input.2.2.1
          (cantorPair input.2.2.2.1
            (cantorPair input.2.2.2.2.1 input.2.2.2.2.2)))) :=
    cantorPair_primrec.comp mode depthResult
  exact (cantorPair_primrec.comp (Primrec.const 1)
    (cantorPair_primrec.comp sort modeResult)).of_eq (fun _ => rfl)

theorem lobSubstitutionCode_primrec_comp
    {sort mode depth term source target : Nat → Nat}
    (sortPR : Primrec sort) (modePR : Primrec mode)
    (depthPR : Primrec depth) (termPR : Primrec term)
    (sourcePR : Primrec source) (targetPR : Primrec target) :
    Primrec (fun input : Nat =>
      lobSubstitutionCode (sort input) (mode input) (depth input)
        (term input) (source input) (target input)) := by
  exact (lobSubstitutionCode_primrec.comp
    (Primrec.pair sortPR
      (Primrec.pair modePR
        (Primrec.pair depthPR
          (Primrec.pair termPR
            (Primrec.pair sourcePR targetPR)))))).of_eq (fun _ => rfl)

theorem lobShiftCode_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobShiftCode input.1 input.2.1 input.2.2) := by
  have inside : Primrec (fun input : Nat × Nat × Nat =>
      cantorPair input.2.1 input.2.2) :=
    cantorPair_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  exact (cantorPair_primrec.comp (Primrec.const 2)
    (cantorPair_primrec.comp Primrec.fst inside)).of_eq (fun _ => rfl)

theorem lobTheorem_substitution_disjoint
    (formulaCode sort mode depth term source target : Nat) :
    lobTheoremCode formulaCode ≠
      lobSubstitutionCode sort mode depth term source target := by
  intro equal
  have same := congrArg cantorLeft equal
  rw [lobTheoremCode_type, lobSubstitutionCode_type] at same
  omega

theorem lobTheorem_shift_disjoint (formulaCode depth source target : Nat) :
    lobTheoremCode formulaCode ≠ lobShiftCode depth source target := by
  intro equal
  have same := congrArg cantorLeft equal
  rw [lobTheoremCode_type, lobShiftCode_type] at same
  omega

theorem lobSubstitution_shift_disjoint
    (sort mode depth term source target shiftDepth shiftSource shiftTarget : Nat) :
    lobSubstitutionCode sort mode depth term source target ≠
      lobShiftCode shiftDepth shiftSource shiftTarget := by
  intro equal
  have same := congrArg cantorLeft equal
  rw [lobSubstitutionCode_type, lobShiftCode_type] at same
  omega

theorem lobTheorem_composition_disjoint
    (formulaCode arguments functions output : Nat) :
    lobTheoremCode formulaCode ≠
      lobCompositionCode arguments functions output := by
  intro equal
  have same := congrArg cantorLeft equal
  rw [lobTheoremCode_type, lobCompositionCode_type] at same
  omega

theorem lobTheoremCode_primrec : Primrec lobTheoremCode :=
  (cantorPair_primrec.comp (Primrec.const 0) Primrec.id).of_eq
    (fun _ => rfl)

def lobBitCallCode (functionCode argumentCodes : Nat) : Nat :=
  bitNodeCode (bitLeafCode 4) (bitNodeCode functionCode argumentCodes)

theorem lobBitCallCode_correct (function : PRCode) (arguments : TermArgs) :
    lobBitCallCode function.code arguments.code =
      (Term.call function arguments).code := rfl

theorem lobBitCallCode_primrec : Primrec₂ lobBitCallCode :=
  (bitNodeCode_primrec.comp₂ (Primrec₂.const (bitLeafCode 4))
    bitNodeCode_primrec).of_eq (fun _ _ => rfl)

def lobBitSuccessorCode (termCode : Nat) : Nat :=
  bitNodeCode (bitLeafCode 1) termCode

theorem lobBitSuccessorCode_correct (term : Term) :
    lobBitSuccessorCode term.code = (Term.successor term).code := rfl

theorem lobBitSuccessorCode_primrec : Primrec lobBitSuccessorCode :=
  (bitNodeCode_primrec.comp (Primrec.const (bitLeafCode 1)) Primrec.id).of_eq
    (fun _ => rfl)

def lobBitImpliesCode (first second : Nat) : Nat :=
  bitNodeCode (bitLeafCode 1) (bitNodeCode first second)

theorem lobBitImpliesCode_correct (first second : Formula) :
    lobBitImpliesCode first.code second.code =
      (Formula.implies first second).code := rfl

theorem lobBitImpliesCode_primrec : Primrec₂ lobBitImpliesCode :=
  (bitNodeCode_primrec.comp₂ (Primrec₂.const (bitLeafCode 1))
    bitNodeCode_primrec).of_eq (fun _ _ => rfl)

def lobBitExistsCode (bodyCode : Nat) : Nat :=
  lobBitImpliesCode (universalFormulaCode (lobBitImpliesCode bodyCode 0)) 0

theorem lobBitExistsCode_correct (body : Formula) :
    lobBitExistsCode body.code = (Formula.exists body).code := rfl

theorem lobBitExistsCode_primrec : Primrec lobBitExistsCode := by
  have negated : Primrec (fun bodyCode : Nat =>
      lobBitImpliesCode bodyCode 0) :=
    lobBitImpliesCode_primrec.comp Primrec.id (Primrec.const 0)
  have universal : Primrec (fun bodyCode : Nat =>
      universalFormulaCode (lobBitImpliesCode bodyCode 0)) :=
    universalFormulaCode_primrec.comp negated
  exact (lobBitImpliesCode_primrec.comp universal (Primrec.const 0)).of_eq
    (fun _ => rfl)

def lobBoxBy (function : PRCode) (formula : Formula) : Formula :=
  Formula.exists (.equal
    (.call function (.cons (.bound 0)
      (.cons (compactNumeral function.code) .nil)))
    (.successor (compactNumeral (lobTheoremCode formula.code))))

def lobBoxBitCode (functionCode formulaCode : Nat) : Nat :=
  let arguments := bitNodeCode (boundTermCode 0)
    (bitNodeCode (compactNumeralBitCode functionCode) 0)
  let call := lobBitCallCode functionCode arguments
  let result := lobBitSuccessorCode
    (compactNumeralBitCode (lobTheoremCode formulaCode))
  lobBitExistsCode (equalFormulaCode call result)

theorem lobBoxBitCode_correct (function : PRCode) (formula : Formula) :
    lobBoxBitCode function.code formula.code =
      (lobBoxBy function formula).code := by
  simp only [lobBoxBitCode, compactNumeralBitCode_correct,
    boundTermCode_correct]
  rfl

theorem lobBoxBitCode_primrec : Primrec₂ lobBoxBitCode := by
  have program : Primrec₂ (fun functionCode (_ : Nat) =>
      compactNumeralBitCode functionCode) :=
    compactNumeralBitCode_primrec.comp₂ Primrec₂.left
  have firstArgument : Primrec₂ (fun functionCode (_ : Nat) =>
      bitNodeCode (compactNumeralBitCode functionCode) 0) :=
    bitNodeCode_primrec.comp₂ program (Primrec₂.const 0)
  have arguments : Primrec₂ (fun functionCode (_ : Nat) =>
      bitNodeCode (boundTermCode 0)
        (bitNodeCode (compactNumeralBitCode functionCode) 0)) :=
    bitNodeCode_primrec.comp₂ (Primrec₂.const (boundTermCode 0))
      firstArgument
  have call : Primrec₂ (fun functionCode (_ : Nat) =>
      lobBitCallCode functionCode
        (bitNodeCode (boundTermCode 0)
          (bitNodeCode (compactNumeralBitCode functionCode) 0))) :=
    lobBitCallCode_primrec.comp₂ Primrec₂.left arguments
  have target : Primrec₂ (fun (_ : Nat) formulaCode =>
      lobTheoremCode formulaCode) :=
    lobTheoremCode_primrec.comp₂ Primrec₂.right
  have result : Primrec₂ (fun (_ : Nat) formulaCode =>
      lobBitSuccessorCode (compactNumeralBitCode
        (lobTheoremCode formulaCode))) :=
    lobBitSuccessorCode_primrec.comp₂
      (compactNumeralBitCode_primrec.comp₂ target)
  exact (lobBitExistsCode_primrec.comp₂
    (equalFormulaCode_primrec.comp₂ call result)).of_eq
      (fun _ _ => rfl)

def lobBoxCantorCode (functionCode formulaCode : Nat) : Nat :=
  bitToCantorCode (lobBoxBitCode functionCode formulaCode)

theorem lobBoxCantorCode_correct (function : PRCode) (formula : Formula) :
    lobBoxCantorCode function.code formula.code =
      (lobBoxBy function formula).cantorCode := by
  rw [lobBoxCantorCode, lobBoxBitCode_correct]
  exact bitToCantorCode_of_formula _

theorem lobBoxCantorCode_primrec : Primrec₂ lobBoxCantorCode :=
  (bitToCantorCode_primrec.comp₂ lobBoxBitCode_primrec).of_eq
    (fun _ _ => rfl)

theorem lobBoxBy_closed (function : PRCode) (formula : Formula) :
    (lobBoxBy function formula).Closed := by
  intro replacement
  simp [lobBoxBy, Formula.exists, Formula.negate,
    Formula.substitute, Term.substitute, TermArgs.substitute,
    underBinder, compactNumeral_substitute]

theorem lobBoxBy_truth (function : PRCode) (formula : Formula)
    (environment : Nat → Nat) :
    (lobBoxBy function formula).TrueIn environment ↔
      ∃ witness, function.eval [witness, function.code] =
        lobTheoremCode formula.code + 1 := by
  rw [lobBoxBy, Formula.trueIn_exists]
  simp only [Formula.TrueIn, Term.value, TermArgs.value, bind,
    compactNumeral_value]

theorem lobBoxBy_numeric_witness (function : PRCode)
    (wellFormed : function.WellFormed) (binary : function.arity = 2)
    (formula : Formula) (witness : Nat)
    (accepted : function.eval [witness, function.code] =
      lobTheoremCode formula.code + 1) :
    Provable (lobBoxBy function formula) := by
  have numeric : Provable (.equal
      (.call function (.cons (numeral witness)
        (.cons (numeral function.code) .nil)))
      (numeral (lobTheoremCode formula.code + 1))) := by
    have calculation := PRCode.provable_numeric function wellFormed
      [witness, function.code] (by simp [binary])
    rw [accepted] at calculation
    simpa only [TermArgs.numerals, List.map_cons, List.map_nil,
      TermArgs.fromList] using calculation
  have inputConverted : Provable (.equal
      (.call function (.cons (numeral witness)
        (.cons (compactNumeral function.code) .nil)))
      (.call function (.cons (numeral witness)
        (.cons (numeral function.code) .nil)))) := by
    simpa only [TermArgs.fromList, List.cons_append, List.nil_append] using
      (provable_call_replace function [numeral witness] []
        (compactNumeral_provable function.code))
  have outputConverted : Provable (.equal
      (numeral (lobTheoremCode formula.code + 1))
      (.successor (compactNumeral (lobTheoremCode formula.code)))) := by
    change Provable (.equal
      (.successor (numeral (lobTheoremCode formula.code)))
      (.successor (compactNumeral (lobTheoremCode formula.code))))
    exact provable_eq_successor (provable_eq_symm
      (compactNumeral_provable (lobTheoremCode formula.code)))
  have matrix : Provable (.equal
      (.call function (.cons (numeral witness)
        (.cons (compactNumeral function.code) .nil)))
       (.successor (compactNumeral (lobTheoremCode formula.code)))) :=
    provable_eq_trans (provable_eq_trans inputConverted numeric)
      outputConverted
  let body : Formula := .equal
    (.call function (.cons (.bound 0)
      (.cons (compactNumeral function.code) .nil)))
    (.successor (compactNumeral (lobTheoremCode formula.code)))
  have instantiated : body.instantiate (numeral witness) =
      .equal (.call function (.cons (numeral witness)
        (.cons (compactNumeral function.code) .nil)))
         (.successor (compactNumeral (lobTheoremCode formula.code))) := by
    simp [body, Formula.instantiate, Formula.substitute, Term.substitute,
      TermArgs.substitute, atZero, compactNumeral_substitute]
  change Provable (Formula.exists body)
  exact provable_exists_from body (numeral witness)
    (by simpa only [instantiated] using matrix)

def lobReadTheoremCode (value : Nat) : Nat :=
  if value = 0 then 0
  else if cantorLeft (value - 1) = 0 then cantorRight (value - 1) + 1
  else 0

def lobReadJudgmentPayload (tag value : Nat) : Nat :=
  if value = 0 then 0
  else if cantorLeft (value - 1) = tag then cantorRight (value - 1) + 1
  else 0

theorem lobReadJudgmentPayload_pair (tag payload : Nat) :
    lobReadJudgmentPayload tag (cantorPair tag payload + 1) = payload + 1 := by
  simp [lobReadJudgmentPayload, cantorLeft_pair, cantorRight_pair]

theorem lobReadJudgmentPayload_primrec : Primrec₂ lobReadJudgmentPayload := by
  have previous : Primrec (fun input : Nat × Nat => input.2 - 1) :=
    Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)
  have zero : PrimrecPred (fun input : Nat × Nat => input.2 = 0) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 0)
  have matching : PrimrecPred (fun input : Nat × Nat =>
      cantorLeft (input.2 - 1) = input.1) :=
    Primrec.eq.comp (cantorLeft_primrec.comp previous) Primrec.fst
  have result : Primrec (fun input : Nat × Nat =>
      cantorRight (input.2 - 1) + 1) :=
    Primrec.succ.comp (cantorRight_primrec.comp previous)
  exact (Primrec.ite zero (Primrec.const 0)
    (Primrec.ite matching result (Primrec.const 0))).to₂.of_eq
      (fun _ _ => rfl)

def lobReadDataPayload (value : Nat) : Nat :=
  lobReadJudgmentPayload 3 value

theorem lobReadDataPayload_data (raw : Nat) :
    lobReadDataPayload (lobDataCode raw + 1) = raw + 1 :=
  lobReadJudgmentPayload_pair 3 raw

theorem lobReadDataPayload_primrec : Primrec lobReadDataPayload :=
  (lobReadJudgmentPayload_primrec.comp (Primrec.const 3) Primrec.id).of_eq
    (fun _ => rfl)

def lobReadCompositionPayload (value : Nat) : Nat :=
  lobReadJudgmentPayload 4 value

theorem lobReadCompositionPayload_composition
    (arguments functions output : Nat) :
    lobReadCompositionPayload
        (lobCompositionCode arguments functions output + 1) =
      cantorPair arguments (cantorPair functions output) + 1 :=
  lobReadJudgmentPayload_pair 4 _

theorem lobReadCompositionPayload_primrec : Primrec lobReadCompositionPayload :=
  (lobReadJudgmentPayload_primrec.comp (Primrec.const 4) Primrec.id).of_eq
    (fun _ => rfl)

def lobReadSubstitutionPayload (value : Nat) : Nat :=
  lobReadJudgmentPayload 1 value

theorem lobReadSubstitutionPayload_substitution
    (sort mode depth term source target : Nat) :
    lobReadSubstitutionPayload
        (lobSubstitutionCode sort mode depth term source target + 1) =
      cantorPair sort (cantorPair mode
        (cantorPair depth (cantorPair term (cantorPair source target)))) + 1 :=
  lobReadJudgmentPayload_pair 1 _

theorem lobReadSubstitutionPayload_primrec :
    Primrec lobReadSubstitutionPayload :=
  (lobReadJudgmentPayload_primrec.comp (Primrec.const 1) Primrec.id).of_eq
    (fun _ => rfl)

def lobSubstitutionFormulaPair (payload : Nat) : Nat :=
  cantorRight (cantorRight (cantorRight (cantorRight payload)))

theorem lobSubstitutionFormulaPair_primrec :
    Primrec lobSubstitutionFormulaPair :=
  (cantorRight_primrec.comp (cantorRight_primrec.comp
    (cantorRight_primrec.comp cantorRight_primrec))).of_eq
      (fun _ => rfl)

def lobSubstitutionSource (payload : Nat) : Nat :=
  cantorLeft (lobSubstitutionFormulaPair payload)

def lobSubstitutionTarget (payload : Nat) : Nat :=
  cantorRight (lobSubstitutionFormulaPair payload)

theorem lobSubstitutionSource_primrec : Primrec lobSubstitutionSource :=
  (cantorLeft_primrec.comp lobSubstitutionFormulaPair_primrec).of_eq
    (fun _ => rfl)

theorem lobSubstitutionTarget_primrec : Primrec lobSubstitutionTarget :=
  (cantorRight_primrec.comp lobSubstitutionFormulaPair_primrec).of_eq
    (fun _ => rfl)

theorem lobSubstitutionSource_code
    (sort mode depth term source target : Nat) :
    lobSubstitutionSource
        (cantorPair sort (cantorPair mode
          (cantorPair depth (cantorPair term (cantorPair source target))))) =
      source := by
  simp [lobSubstitutionSource, lobSubstitutionFormulaPair,
    cantorLeft_pair, cantorRight_pair]

theorem lobSubstitutionTarget_code
    (sort mode depth term source target : Nat) :
    lobSubstitutionTarget
        (cantorPair sort (cantorPair mode
          (cantorPair depth (cantorPair term (cantorPair source target))))) =
      target := by
  simp [lobSubstitutionTarget, lobSubstitutionFormulaPair,
    cantorRight_pair]

def lobWriteTheoremCode (value : Nat) : Nat :=
  if value = 0 then 0 else lobTheoremCode (value - 1) + 1

def lobConclusionToCantor (value : Nat) : Nat :=
  if value = 0 then 0 else bitToCantorCode (value - 1) + 1

def lobConclusionToBit (value : Nat) : Nat :=
  if value = 0 then 0 else cantorToBitCode (value - 1) + 1

theorem lobConclusionToCantor_formula (formula : Formula) :
    lobConclusionToCantor (formula.code + 1) = formula.cantorCode + 1 := by
  simp [lobConclusionToCantor, bitToCantorCode_of_formula]

theorem lobConclusionToBit_formula (formula : Formula) :
    lobConclusionToBit (formula.cantorCode + 1) = formula.code + 1 := by
  simp [lobConclusionToBit, cantorToBitCode_of_formula]

theorem lobReadTheoremCode_theorem (formulaCode : Nat) :
    lobReadTheoremCode (lobTheoremCode formulaCode + 1) =
      formulaCode + 1 := by
  simp [lobReadTheoremCode, lobTheoremCode, cantorLeft_pair,
    cantorRight_pair]

theorem lobWriteTheoremCode_theorem (formulaCode : Nat) :
    lobWriteTheoremCode (formulaCode + 1) =
      lobTheoremCode formulaCode + 1 := by
  simp [lobWriteTheoremCode]

theorem lobReadTheoremCode_substitution
    (sort mode depth term source target : Nat) :
    lobReadTheoremCode
        (lobSubstitutionCode sort mode depth term source target + 1) = 0 := by
  simp [lobReadTheoremCode, lobSubstitutionCode, cantorLeft_pair]

theorem lobReadTheoremCode_shift (depth source target : Nat) :
    lobReadTheoremCode (lobShiftCode depth source target + 1) = 0 := by
  simp [lobReadTheoremCode, lobShiftCode, cantorLeft_pair]

theorem lobReadTheoremCode_data (raw : Nat) :
    lobReadTheoremCode (lobDataCode raw + 1) = 0 := by
  simp [lobReadTheoremCode, lobDataCode, cantorLeft_pair]

theorem lobReadTheoremCode_primrec : Primrec lobReadTheoremCode := by
  have previous : Primrec (fun value : Nat => value - 1) :=
    Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  have tag : PrimrecPred (fun value : Nat =>
      cantorLeft (value - 1) = 0) :=
    Primrec.eq.comp (cantorLeft_primrec.comp previous) (Primrec.const 0)
  have body : Primrec (fun value : Nat =>
      cantorRight (value - 1) + 1) :=
    Primrec.succ.comp (cantorRight_primrec.comp previous)
  have zero : PrimrecPred (fun value : Nat => value = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  exact (Primrec.ite zero (Primrec.const 0)
    (Primrec.ite tag body (Primrec.const 0))).of_eq (fun _ => rfl)

theorem lobWriteTheoremCode_primrec : Primrec lobWriteTheoremCode := by
  have previous : Primrec (fun value : Nat => value - 1) :=
    Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  have body : Primrec (fun value : Nat =>
      lobTheoremCode (value - 1) + 1) :=
    Primrec.succ.comp (lobTheoremCode_primrec.comp previous)
  have zero : PrimrecPred (fun value : Nat => value = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  exact (Primrec.ite zero (Primrec.const 0) body).of_eq (fun _ => rfl)

theorem lobConclusionToCantor_primrec : Primrec lobConclusionToCantor := by
  have previous : Primrec (fun value : Nat => value - 1) :=
    Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  have body : Primrec (fun value : Nat =>
      bitToCantorCode (value - 1) + 1) :=
    Primrec.succ.comp (bitToCantorCode_primrec.comp previous)
  have zero : PrimrecPred (fun value : Nat => value = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  exact (Primrec.ite zero (Primrec.const 0) body).of_eq (fun _ => rfl)

theorem lobConclusionToBit_primrec : Primrec lobConclusionToBit := by
  have previous : Primrec (fun value : Nat => value - 1) :=
    Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  have body : Primrec (fun value : Nat =>
      cantorToBitCode (value - 1) + 1) :=
    Primrec.succ.comp (cantorToBitCode_primrec.comp previous)
  have zero : PrimrecPred (fun value : Nat => value = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  exact (Primrec.ite zero (Primrec.const 0) body).of_eq (fun _ => rfl)

def lobMPCode (first second : Nat) : Nat :=
  lobWriteTheoremCode
    (lobConclusionToBit (cantorModusPonensCode
      (lobConclusionToCantor (lobReadTheoremCode first))
      (lobConclusionToCantor (lobReadTheoremCode second))))

def lobGenCode (first : Nat) : Nat :=
  lobWriteTheoremCode (lobConclusionToBit
    (cantorUniversalCode (lobConclusionToCantor (lobReadTheoremCode first))))

def lobReflectCode (first functionCode : Nat) : Nat :=
  let input := lobReadTheoremCode first
  if input = 0 then 0
  else lobTheoremCode (lobBoxBitCode functionCode (input - 1)) + 1

theorem lobMPCode_primrec : Primrec₂ lobMPCode :=
  (lobWriteTheoremCode_primrec.comp₂
    (lobConclusionToBit_primrec.comp₂
      (cantorModusPonensCode_primrec.comp₂
        (lobConclusionToCantor_primrec.comp₂
          (lobReadTheoremCode_primrec.comp₂ Primrec₂.left))
        (lobConclusionToCantor_primrec.comp₂
          (lobReadTheoremCode_primrec.comp₂ Primrec₂.right))))).of_eq
        (fun _ _ => rfl)

theorem lobGenCode_primrec : Primrec lobGenCode :=
  (lobWriteTheoremCode_primrec.comp
    (lobConclusionToBit_primrec.comp
      (cantorUniversalCode_primrec.comp
        (lobConclusionToCantor_primrec.comp
          lobReadTheoremCode_primrec)))).of_eq
      (fun _ => rfl)

theorem lobReflectCode_primrec : Primrec₂ lobReflectCode := by
  have input : Primrec₂ (fun first (_ : Nat) => lobReadTheoremCode first) :=
    lobReadTheoremCode_primrec.comp₂ Primrec₂.left
  have zero : PrimrecPred (fun value : Nat × Nat =>
      lobReadTheoremCode value.1 = 0) :=
    Primrec.eq.comp (lobReadTheoremCode_primrec.comp Primrec.fst)
      (Primrec.const 0)
  have previous : Primrec₂ (fun first (_ : Nat) =>
      lobReadTheoremCode first - 1) :=
    Primrec.nat_sub.comp₂ input (Primrec₂.const 1)
  have box : Primrec₂ (fun first functionCode =>
      lobBoxBitCode functionCode (lobReadTheoremCode first - 1)) :=
    lobBoxBitCode_primrec.comp₂ Primrec₂.right previous
  have result : Primrec₂ (fun first functionCode =>
      lobTheoremCode
        (lobBoxBitCode functionCode (lobReadTheoremCode first - 1)) + 1) :=
    Primrec.succ.comp₂ (lobTheoremCode_primrec.comp₂ box)
  exact ((Primrec.ite zero (Primrec.const 0) result).to₂).of_eq
    (fun _ _ => rfl)

theorem lobMPCode_correct (implication premise : Formula) :
    lobMPCode (lobTheoremCode implication.code + 1)
      (lobTheoremCode premise.code + 1) =
      match concludeImplication (some implication) (some premise) with
      | none => 0
      | some conclusion => lobTheoremCode conclusion.code + 1 := by
  rw [lobMPCode, lobReadTheoremCode_theorem,
    lobReadTheoremCode_theorem,
    lobConclusionToCantor_formula, lobConclusionToCantor_formula]
  have computed := cantorModusPonensCode_correct
    (some implication) (some premise)
  simp only [cantorConclusionCode] at computed
  rw [computed]
  cases concludeImplication (some implication) (some premise) with
  | none => rfl
  | some conclusion =>
      rw [lobConclusionToBit_formula, lobWriteTheoremCode_theorem]

theorem lobMPCode_implies (premise conclusion : Formula) :
    lobMPCode
        (lobTheoremCode (Formula.implies premise conclusion).code + 1)
        (lobTheoremCode premise.code + 1) =
      lobTheoremCode conclusion.code + 1 := by
  simpa [concludeImplication] using
    lobMPCode_correct (.implies premise conclusion) premise

theorem lobGenCode_universal (formula : Formula) :
    lobGenCode (lobTheoremCode formula.code + 1) =
      lobTheoremCode (Formula.universal formula).code + 1 := by
  rw [lobGenCode, lobReadTheoremCode_theorem,
    lobConclusionToCantor_formula]
  have computed : cantorUniversalCode (formula.cantorCode + 1) =
      (Formula.universal formula).cantorCode + 1 := by
    simpa [cantorConclusionCode] using
      (cantorUniversalCode_correct (some formula))
  rw [computed]
  rw [lobConclusionToBit_formula, lobWriteTheoremCode_theorem]

theorem lobReflectCode_box (function : PRCode) (formula : Formula) :
    lobReflectCode (lobTheoremCode formula.code + 1) function.code =
      lobTheoremCode (lobBoxBy function formula).code + 1 := by
  simp only [lobReflectCode, lobReadTheoremCode_theorem,
    Nat.add_sub_cancel_right]
  simp [lobBoxBitCode_correct]

def lobCompositionNilResult (first : Nat) : Nat :=
  let arguments := lobReadDataPayload first
  if arguments = 0 then 0
  else if cantorTermArgsValid (arguments - 1) then
    lobCompositionCode (arguments - 1) 0 0 + 1
  else 0

theorem lobCompositionNilResult_primrec : Primrec lobCompositionNilResult := by
  have previous : Primrec (fun first : Nat => lobReadDataPayload first - 1) :=
    Primrec.nat_sub.comp lobReadDataPayload_primrec (Primrec.const 1)
  have zero : PrimrecPred (fun first : Nat =>
      lobReadDataPayload first = 0) :=
    Primrec.eq.comp lobReadDataPayload_primrec (Primrec.const 0)
  have valid : PrimrecPred (fun first : Nat =>
      cantorTermArgsValid (lobReadDataPayload first - 1) = true) :=
    Primrec.eq.comp (cantorTermArgsValid_primrec.comp previous)
      (Primrec.const true)
  have body : Primrec (fun first : Nat =>
      lobCompositionCode (lobReadDataPayload first - 1) 0 0 + 1) :=
    Primrec.succ.comp (cantorPair_primrec.comp (Primrec.const 4)
      (cantorPair_primrec.comp previous
        (Primrec.const (cantorPair 0 0))))
  exact (Primrec.ite zero (Primrec.const 0)
    (Primrec.ite valid body (Primrec.const 0))).of_eq (fun _ => rfl)

theorem lobCompositionNilResult_complete (arguments : TermArgs) :
    lobCompositionNilResult (lobDataCode (cantorEncode arguments) + 1) =
      lobCompositionCode (cantorEncode arguments) 0 0 + 1 := by
  have valid : cantorTermArgsValid (cantorEncode arguments) = true := by
    rw [cantorTermArgsValid_correct]
    change (TermArgs.ofTree (cantorTreeOf
      (cantorTreeCode arguments.toTree))).isSome = true
    simp [cantorTreeOf_code, TermArgs.ofTree_toTree]
  simp [lobCompositionNilResult, lobReadDataPayload_data, valid]

theorem lobCompositionNilResult_sound (first : Nat) :
    lobAuxJudgmentSound (lobCompositionNilResult first) := by
  by_cases zero : lobReadDataPayload first = 0
  · exact Or.inl (by simp [lobCompositionNilResult, zero])
  · let raw := lobReadDataPayload first - 1
    cases decoded : TermArgs.ofTree (cantorTreeOf raw) with
    | none =>
        have invalid : cantorTermArgsValid raw = false := by
          simp [cantorTermArgsValid_correct, decoded]
        exact Or.inl (by
          simp [lobCompositionNilResult, zero, show
            lobReadDataPayload first - 1 = raw from rfl, invalid])
    | some arguments =>
        have valid : cantorTermArgsValid raw = true := by
          simp [cantorTermArgsValid_correct, decoded]
        have tree : cantorTreeOf raw = arguments.toTree :=
          (TermArgs.toTree_of_ofTree arguments _ decoded).symm
        have code : raw = cantorEncode arguments := by
          change raw = cantorTreeCode arguments.toTree
          rw [← tree, cantorTreeCode_of]
        have validCode : cantorTermArgsValid (cantorEncode arguments) = true := by
          rw [← code]
          exact valid
        have result : lobCompositionNilResult first =
            lobCompositionCode (cantorEncode arguments) 0 0 + 1 := by
          simp [lobCompositionNilResult, zero, show
            lobReadDataPayload first - 1 = raw from rfl, code, validCode]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨_, _, _, result, lobCompositionCorrect_code arguments .nil⟩))))

def lobCompositionConsResult (children : Nat) : Nat :=
  let state := lobReadCompositionPayload (cantorLeft children)
  let function := lobReadDataPayload (cantorLeft (cantorRight children))
  if state = 0 then 0
  else if function = 0 then 0
  else if cantorPRCodeValid (function - 1) then
    let record := state - 1
    let arguments := cantorLeft record
    let tail := cantorRight record
    lobCompositionCode arguments
      (cantorRawNodeCode (function - 1) (cantorLeft tail))
      (cantorRawNodeCode
        (cantorTermCallCode (function - 1) arguments) (cantorRight tail)) + 1
  else 0

theorem lobCompositionConsResult_primrec :
    Primrec lobCompositionConsResult := by
  have second : Primrec (fun children : Nat =>
      cantorLeft (cantorRight children)) :=
    cantorLeft_primrec.comp cantorRight_primrec
  have state : Primrec (fun children : Nat =>
      lobReadCompositionPayload (cantorLeft children)) :=
    lobReadCompositionPayload_primrec.comp cantorLeft_primrec
  have function : Primrec (fun children : Nat =>
      lobReadDataPayload (cantorLeft (cantorRight children))) :=
    lobReadDataPayload_primrec.comp second
  have record : Primrec (fun children : Nat =>
      lobReadCompositionPayload (cantorLeft children) - 1) :=
    Primrec.nat_sub.comp state (Primrec.const 1)
  have functionCode : Primrec (fun children : Nat =>
      lobReadDataPayload (cantorLeft (cantorRight children)) - 1) :=
    Primrec.nat_sub.comp function (Primrec.const 1)
  have arguments : Primrec (fun children : Nat =>
      cantorLeft (lobReadCompositionPayload (cantorLeft children) - 1)) :=
    cantorLeft_primrec.comp record
  have tail : Primrec (fun children : Nat =>
      cantorRight (lobReadCompositionPayload (cantorLeft children) - 1)) :=
    cantorRight_primrec.comp record
  have functions : Primrec (fun children : Nat =>
      cantorLeft (cantorRight
        (lobReadCompositionPayload (cantorLeft children) - 1))) :=
    cantorLeft_primrec.comp tail
  have output : Primrec (fun children : Nat =>
      cantorRight (cantorRight
        (lobReadCompositionPayload (cantorLeft children) - 1))) :=
    cantorRight_primrec.comp tail
  have updatedFunctions : Primrec (fun children : Nat =>
      cantorRawNodeCode
        (lobReadDataPayload (cantorLeft (cantorRight children)) - 1)
        (cantorLeft (cantorRight
          (lobReadCompositionPayload (cantorLeft children) - 1)))) :=
    cantorRawNodeCode_primrec.comp functionCode functions
  have updatedOutput : Primrec (fun children : Nat =>
      cantorRawNodeCode
        (cantorTermCallCode
          (lobReadDataPayload (cantorLeft (cantorRight children)) - 1)
          (cantorLeft (lobReadCompositionPayload (cantorLeft children) - 1)))
        (cantorRight (cantorRight
          (lobReadCompositionPayload (cantorLeft children) - 1)))) :=
    cantorRawNodeCode_primrec.comp
      (cantorTermCallCode_primrec.comp functionCode arguments) output
  have result : Primrec (fun children : Nat =>
      lobCompositionCode
        (cantorLeft (lobReadCompositionPayload (cantorLeft children) - 1))
        (cantorRawNodeCode
          (lobReadDataPayload (cantorLeft (cantorRight children)) - 1)
          (cantorLeft (cantorRight
            (lobReadCompositionPayload (cantorLeft children) - 1))))
        (cantorRawNodeCode
          (cantorTermCallCode
            (lobReadDataPayload (cantorLeft (cantorRight children)) - 1)
            (cantorLeft (lobReadCompositionPayload (cantorLeft children) - 1)))
          (cantorRight (cantorRight
            (lobReadCompositionPayload (cantorLeft children) - 1)))) + 1) :=
    Primrec.succ.comp (cantorPair_primrec.comp (Primrec.const 4)
      (cantorPair_primrec.comp arguments
        (cantorPair_primrec.comp updatedFunctions updatedOutput)))
  have emptyState : PrimrecPred (fun children : Nat =>
      lobReadCompositionPayload (cantorLeft children) = 0) :=
    Primrec.eq.comp state (Primrec.const 0)
  have emptyFunction : PrimrecPred (fun children : Nat =>
      lobReadDataPayload (cantorLeft (cantorRight children)) = 0) :=
    Primrec.eq.comp function (Primrec.const 0)
  have valid : PrimrecPred (fun children : Nat =>
      cantorPRCodeValid
        (lobReadDataPayload (cantorLeft (cantorRight children)) - 1) = true) :=
    Primrec.eq.comp (cantorPRCodeValid_primrec.comp functionCode)
      (Primrec.const true)
  exact (Primrec.ite emptyState (Primrec.const 0)
    (Primrec.ite emptyFunction (Primrec.const 0)
      (Primrec.ite valid result (Primrec.const 0)))).of_eq
        (fun _ => rfl)

theorem lobCompositionConsResult_complete
    (arguments : TermArgs) (functions : PRArgs) (function : PRCode)
    (first second extra : Nat)
    (firstState : first = lobCompositionCode (cantorEncode arguments)
      (cantorEncode functions) (cantorEncode (functions.composed arguments)) + 1)
    (secondState : lobReadDataPayload second = cantorEncode function + 1) :
    lobCompositionConsResult (cantorPair first (cantorPair second extra)) =
      lobCompositionCode (cantorEncode arguments)
        (cantorEncode (PRArgs.cons function functions))
        (cantorEncode ((PRArgs.cons function functions).composed arguments)) + 1 := by
  have valid : cantorPRCodeValid (cantorEncode function) = true := by
    rw [cantorPRCodeValid_correct]
    change (PRCode.ofTree (cantorTreeOf
      (cantorTreeCode function.toTree))).isSome = true
    simp [cantorTreeOf_code, PRCode.ofTree_toTree]
  simp only [lobCompositionConsResult, cantorLeft_pair, cantorRight_pair,
    firstState, lobReadCompositionPayload_composition, secondState,
    Nat.add_sub_cancel_right, Nat.add_one_ne_zero, ↓reduceIte, valid]
  rfl

theorem lobReadCompositionPayload_of_sound (first : Nat)
    (sound : lobAuxJudgmentSound first)
    (nonzero : lobReadCompositionPayload first ≠ 0) :
    ∃ arguments functions output : Nat,
      first = lobCompositionCode arguments functions output + 1 ∧
        lobCompositionCorrect arguments functions output := by
  rcases sound with zero | ⟨formula, code, _⟩ |
    ⟨sort, mode, depth, term, source, target, code, _⟩ |
    ⟨depth, source, target, code, _⟩ | ⟨raw, code⟩ |
    ⟨arguments, functions, output, code, correct⟩
  · exact (nonzero (by simp [zero, lobReadCompositionPayload,
      lobReadJudgmentPayload])).elim
  · rw [code] at nonzero
    simp [lobReadCompositionPayload, lobReadJudgmentPayload,
      lobTheoremCode, cantorLeft_pair] at nonzero
  · rw [code] at nonzero
    simp [lobReadCompositionPayload, lobReadJudgmentPayload,
      lobSubstitutionCode, cantorLeft_pair] at nonzero
  · rw [code] at nonzero
    simp [lobReadCompositionPayload, lobReadJudgmentPayload,
      lobShiftCode, cantorLeft_pair] at nonzero
  · rw [code] at nonzero
    simp [lobReadCompositionPayload, lobReadJudgmentPayload,
      lobDataCode, cantorLeft_pair] at nonzero
  · exact ⟨arguments, functions, output, code, correct⟩

theorem lobReadSubstitutionPayload_of_sound (first : Nat)
    (sound : lobAuxJudgmentSound first)
    (nonzero : lobReadSubstitutionPayload first ≠ 0) :
    ∃ sort mode depth term source target : Nat,
      first = lobSubstitutionCode sort mode depth term source target + 1 ∧
        lobSubstitutionCorrect sort mode depth term source target := by
  rcases sound with zero | ⟨formula, code, _⟩ |
    ⟨sort, mode, depth, term, source, target, code, correct⟩ |
    ⟨depth, source, target, code, _⟩ | ⟨raw, code⟩ |
    ⟨arguments, functions, output, code, _⟩
  · exact (nonzero (by simp [zero, lobReadSubstitutionPayload,
      lobReadJudgmentPayload])).elim
  · rw [code] at nonzero
    simp [lobReadSubstitutionPayload, lobReadJudgmentPayload,
      lobTheoremCode, cantorLeft_pair] at nonzero
  · exact ⟨sort, mode, depth, term, source, target, code, correct⟩
  · rw [code] at nonzero
    simp [lobReadSubstitutionPayload, lobReadJudgmentPayload,
      lobShiftCode, cantorLeft_pair] at nonzero
  · rw [code] at nonzero
    simp [lobReadSubstitutionPayload, lobReadJudgmentPayload,
      lobDataCode, cantorLeft_pair] at nonzero
  · rw [code] at nonzero
    simp [lobReadSubstitutionPayload, lobReadJudgmentPayload,
      lobCompositionCode, cantorLeft_pair] at nonzero

def lobReadShiftPayload (value : Nat) : Nat :=
  lobReadJudgmentPayload 2 value

theorem lobReadShiftPayload_shift (depth source target : Nat) :
    lobReadShiftPayload (lobShiftCode depth source target + 1) =
      cantorPair depth (cantorPair source target) + 1 :=
  lobReadJudgmentPayload_pair 2 _

theorem lobReadShiftPayload_primrec : Primrec lobReadShiftPayload :=
  (lobReadJudgmentPayload_primrec.comp (Primrec.const 2) Primrec.id).of_eq
    (fun _ => rfl)

theorem lobReadShiftPayload_of_sound (second : Nat)
    (sound : lobAuxJudgmentSound second)
    (nonzero : lobReadShiftPayload second ≠ 0) :
    ∃ depth source target : Nat,
      second = lobShiftCode depth source target + 1 ∧
        ∃ original : Term,
          source = original.cantorCode ∧
          target = (cantorTermShiftAt depth original).cantorCode := by
  rcases sound with zero | ⟨formula, code, _⟩ |
    ⟨sort, mode, depth, term, source, target, code, _⟩ |
    ⟨depth, source, target, code, correct⟩ | ⟨raw, code⟩ |
    ⟨arguments, functions, output, code, _⟩
  · exact (nonzero (by simp [zero, lobReadShiftPayload,
      lobReadJudgmentPayload])).elim
  · rw [code] at nonzero
    simp [lobReadShiftPayload, lobReadJudgmentPayload,
      lobTheoremCode, cantorLeft_pair] at nonzero
  · rw [code] at nonzero
    simp [lobReadShiftPayload, lobReadJudgmentPayload,
      lobSubstitutionCode, cantorLeft_pair] at nonzero
  · exact ⟨depth, source, target, code, correct⟩
  · rw [code] at nonzero
    simp [lobReadShiftPayload, lobReadJudgmentPayload,
      lobDataCode, cantorLeft_pair] at nonzero
  · rw [code] at nonzero
    simp [lobReadShiftPayload, lobReadJudgmentPayload,
      lobCompositionCode, cantorLeft_pair] at nonzero

theorem lobCompositionConsResult_sound (first second extra : Nat)
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound
      (lobCompositionConsResult (cantorPair first (cantorPair second extra))) := by
  by_cases zero : lobReadCompositionPayload first = 0
  · exact Or.inl (by simp [lobCompositionConsResult,
      cantorLeft_pair, zero])
  · by_cases zeroFunction : lobReadDataPayload second = 0
    · exact Or.inl (by simp [lobCompositionConsResult,
        cantorLeft_pair, cantorRight_pair, zeroFunction])
    · let raw := lobReadDataPayload second - 1
      cases decoded : PRCode.ofTree (cantorTreeOf raw) with
      | none =>
          have invalid : cantorPRCodeValid raw = false := by
            simp [cantorPRCodeValid_correct, decoded]
          exact Or.inl (by
            simp [lobCompositionConsResult, cantorLeft_pair, cantorRight_pair,
              zeroFunction, show
              lobReadDataPayload second - 1 = raw from rfl, invalid])
      | some function =>
          have tree : cantorTreeOf raw = function.toTree :=
            (PRCode.toTree_of_ofTree function _ decoded).symm
          have code : raw = cantorEncode function := by
            change raw = cantorTreeCode function.toTree
            rw [← tree, cantorTreeCode_of]
          obtain ⟨argumentsCode, functionsCode, outputCode,
              firstCode, correct⟩ :=
            lobReadCompositionPayload_of_sound first firstSound zero
          obtain ⟨arguments, functions, output,
              argumentsEq, functionsEq, outputEq, composedEq⟩ := correct
          have matchingFirst : first =
              lobCompositionCode (cantorEncode arguments)
                (cantorEncode functions)
                (cantorEncode (functions.composed arguments)) + 1 := by
            rw [firstCode, argumentsEq, functionsEq, outputEq, composedEq]
          have matchingSecond : lobReadDataPayload second =
              cantorEncode function + 1 := by
            dsimp [raw] at code
            omega
          have result := lobCompositionConsResult_complete
            arguments functions function first second extra
            matchingFirst matchingSecond
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨_, _, _, result,
              lobCompositionCorrect_code arguments
                (PRArgs.cons function functions)⟩))))

def lobCompositionFunctionCode (outer functions arity : Nat) : Nat :=
  cantorRawNodeCode 4
    (cantorRawNodeCode outer (cantorRawNodeCode functions (2 * arity)))

theorem lobCompositionFunctionCode_correct
    (outer : PRCode) (functions : PRArgs) (arity : Nat) :
    lobCompositionFunctionCode (cantorEncode outer)
        (cantorEncode functions) arity =
      cantorEncode (PRCode.composition outer functions arity) := rfl

theorem lobCompositionFunctionCode_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobCompositionFunctionCode input.1 input.2.1 input.2.2) := by
  have doubled : Primrec (fun input : Nat × Nat × Nat =>
      2 * input.2.2) :=
    Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.snd.comp Primrec.snd)
  have inner : Primrec (fun input : Nat × Nat × Nat =>
      cantorRawNodeCode input.2.1 (2 * input.2.2)) :=
    cantorRawNodeCode_primrec.comp (Primrec.fst.comp Primrec.snd) doubled
  have body : Primrec (fun input : Nat × Nat × Nat =>
      cantorRawNodeCode input.1
        (cantorRawNodeCode input.2.1 (2 * input.2.2))) :=
    cantorRawNodeCode_primrec.comp Primrec.fst inner
  exact (cantorRawNodeCode_primrec.comp (Primrec.const 4) body).of_eq
    (fun _ => rfl)

def lobCompositionAxiomLeftTerm (packed : Nat) : Nat :=
  let record := cantorLeft packed
  let parameters := cantorRight packed
  cantorTermCallCode
    (lobCompositionFunctionCode (cantorLeft parameters)
      (cantorLeft (cantorRight record)) (cantorRight parameters))
    (cantorLeft record)

theorem lobCompositionAxiomLeftTerm_primrec :
    Primrec lobCompositionAxiomLeftTerm := by
  have record : Primrec (fun packed : Nat => cantorLeft packed) :=
    cantorLeft_primrec
  have parameters : Primrec (fun packed : Nat => cantorRight packed) :=
    cantorRight_primrec
  have arguments : Primrec (fun packed : Nat =>
      cantorLeft (cantorLeft packed)) := cantorLeft_primrec.comp record
  have functions : Primrec (fun packed : Nat =>
      cantorLeft (cantorRight (cantorLeft packed))) :=
    cantorLeft_primrec.comp (cantorRight_primrec.comp record)
  have outer : Primrec (fun packed : Nat =>
      cantorLeft (cantorRight packed)) :=
    cantorLeft_primrec.comp parameters
  have arity : Primrec (fun packed : Nat =>
      cantorRight (cantorRight packed)) :=
    cantorRight_primrec.comp parameters
  have doubled : Primrec (fun packed : Nat =>
      2 * cantorRight (cantorRight packed)) :=
    Primrec.nat_mul.comp (Primrec.const 2) arity
  have inner : Primrec (fun packed : Nat =>
      cantorRawNodeCode
        (cantorLeft (cantorRight (cantorLeft packed)))
        (2 * cantorRight (cantorRight packed))) :=
    cantorRawNodeCode_primrec.comp functions doubled
  have middle : Primrec (fun packed : Nat =>
      cantorRawNodeCode (cantorLeft (cantorRight packed))
        (cantorRawNodeCode
          (cantorLeft (cantorRight (cantorLeft packed)))
          (2 * cantorRight (cantorRight packed)))) :=
    cantorRawNodeCode_primrec.comp outer inner
  have composition : Primrec (fun packed : Nat =>
      lobCompositionFunctionCode
        (cantorLeft (cantorRight packed))
        (cantorLeft (cantorRight (cantorLeft packed)))
        (cantorRight (cantorRight packed))) :=
    (cantorRawNodeCode_primrec.comp (Primrec.const 4) middle).of_eq
      (fun _ => rfl)
  exact (cantorTermCallCode_primrec.comp composition arguments).of_eq
    (fun _ => rfl)

def lobCompositionAxiomRightTerm (packed : Nat) : Nat :=
  let record := cantorLeft packed
  let parameters := cantorRight packed
  cantorTermCallCode (cantorLeft parameters)
    (cantorRight (cantorRight record))

theorem lobCompositionAxiomRightTerm_primrec :
    Primrec lobCompositionAxiomRightTerm := by
  have outer : Primrec (fun packed : Nat =>
      cantorLeft (cantorRight packed)) :=
    cantorLeft_primrec.comp cantorRight_primrec
  have output : Primrec (fun packed : Nat =>
      cantorRight (cantorRight (cantorLeft packed))) :=
    cantorRight_primrec.comp (cantorRight_primrec.comp cantorLeft_primrec)
  exact (cantorTermCallCode_primrec.comp outer output).of_eq
    (fun _ => rfl)

def lobCompositionAxiomFormula (packed : Nat) : Nat :=
  cantorEqualCode (lobCompositionAxiomLeftTerm packed)
    (lobCompositionAxiomRightTerm packed)

theorem lobCompositionAxiomFormula_primrec :
    Primrec lobCompositionAxiomFormula :=
  (cantorEqualCode_primrec.comp
    lobCompositionAxiomLeftTerm_primrec
    lobCompositionAxiomRightTerm_primrec).of_eq (fun _ => rfl)

theorem lobCompositionAxiomFormula_correct
    (outer : PRCode) (functions : PRArgs) (arity : Nat)
    (arguments : TermArgs) :
    lobCompositionAxiomFormula
        (cantorPair
          (cantorPair (cantorEncode arguments)
            (cantorPair (cantorEncode functions)
              (cantorEncode (functions.composed arguments))))
          (cantorPair (cantorEncode outer) arity)) =
      (AxiomCode.primitiveComposition outer functions arity arguments).formula.cantorCode := by
  simp only [lobCompositionAxiomFormula, lobCompositionAxiomLeftTerm,
    lobCompositionAxiomRightTerm, cantorLeft_pair, cantorRight_pair,
    lobCompositionFunctionCode_correct, cantorTermCallCode_correct]
  rfl

def lobCompositionAxiomBody (packed : Nat) : Nat :=
  if cantorPRCodeValid (cantorLeft (cantorRight packed)) then
    lobTheoremCode (cantorToBitCode (lobCompositionAxiomFormula packed)) + 1
  else 0

theorem lobCompositionAxiomBody_primrec :
    Primrec lobCompositionAxiomBody := by
  have outer : Primrec (fun packed : Nat =>
      cantorLeft (cantorRight packed)) :=
    cantorLeft_primrec.comp cantorRight_primrec
  have valid : PrimrecPred (fun packed : Nat =>
      cantorPRCodeValid (cantorLeft (cantorRight packed)) = true) :=
    Primrec.eq.comp (cantorPRCodeValid_primrec.comp outer)
      (Primrec.const true)
  have result : Primrec (fun packed : Nat =>
      lobTheoremCode (cantorToBitCode
        (lobCompositionAxiomFormula packed)) + 1) :=
    Primrec.succ.comp
      (lobTheoremCode_primrec.comp
        (cantorToBitCode_primrec.comp lobCompositionAxiomFormula_primrec))
  exact (Primrec.ite valid result (Primrec.const 0)).of_eq
    (fun _ => rfl)

def lobCompositionAxiomResult (children : Nat) : Nat :=
  let state := lobReadCompositionPayload (cantorLeft children)
  let parameters := lobReadDataPayload (cantorLeft (cantorRight children))
  if state = 0 then 0
  else if parameters = 0 then 0
  else lobCompositionAxiomBody (cantorPair (state - 1) (parameters - 1))

theorem lobCompositionAxiomResult_primrec :
    Primrec lobCompositionAxiomResult := by
  have state : Primrec (fun children : Nat =>
      lobReadCompositionPayload (cantorLeft children)) :=
    lobReadCompositionPayload_primrec.comp cantorLeft_primrec
  have parameters : Primrec (fun children : Nat =>
      lobReadDataPayload (cantorLeft (cantorRight children))) :=
    lobReadDataPayload_primrec.comp
      (cantorLeft_primrec.comp cantorRight_primrec)
  have previousState : Primrec (fun children : Nat =>
      lobReadCompositionPayload (cantorLeft children) - 1) :=
    Primrec.nat_sub.comp state (Primrec.const 1)
  have previousParameters : Primrec (fun children : Nat =>
      lobReadDataPayload (cantorLeft (cantorRight children)) - 1) :=
    Primrec.nat_sub.comp parameters (Primrec.const 1)
  have packed : Primrec (fun children : Nat =>
      cantorPair
        (lobReadCompositionPayload (cantorLeft children) - 1)
        (lobReadDataPayload (cantorLeft (cantorRight children)) - 1)) :=
    cantorPair_primrec.comp previousState previousParameters
  have body : Primrec (fun children : Nat =>
      lobCompositionAxiomBody (cantorPair
        (lobReadCompositionPayload (cantorLeft children) - 1)
        (lobReadDataPayload (cantorLeft (cantorRight children)) - 1))) :=
    lobCompositionAxiomBody_primrec.comp packed
  have emptyState : PrimrecPred (fun children : Nat =>
      lobReadCompositionPayload (cantorLeft children) = 0) :=
    Primrec.eq.comp state (Primrec.const 0)
  have emptyParameters : PrimrecPred (fun children : Nat =>
      lobReadDataPayload (cantorLeft (cantorRight children)) = 0) :=
    Primrec.eq.comp parameters (Primrec.const 0)
  exact (Primrec.ite emptyState (Primrec.const 0)
    (Primrec.ite emptyParameters (Primrec.const 0) body)).of_eq
      (fun _ => rfl)

theorem lobCompositionAxiomResult_complete
    (arguments : TermArgs) (functions : PRArgs) (outer : PRCode)
    (arity first second extra : Nat)
    (firstState : first = lobCompositionCode (cantorEncode arguments)
      (cantorEncode functions) (cantorEncode (functions.composed arguments)) + 1)
    (secondState : lobReadDataPayload second =
      cantorPair (cantorEncode outer) arity + 1) :
    lobCompositionAxiomResult (cantorPair first (cantorPair second extra)) =
      lobTheoremCode
        (AxiomCode.primitiveComposition outer functions arity arguments).formula.code + 1 := by
  have valid : cantorPRCodeValid (cantorEncode outer) = true := by
    rw [cantorPRCodeValid_correct]
    change (PRCode.ofTree (cantorTreeOf
      (cantorTreeCode outer.toTree))).isSome = true
    simp [cantorTreeOf_code, PRCode.ofTree_toTree]
  simp only [lobCompositionAxiomResult, cantorLeft_pair, cantorRight_pair,
    firstState, lobReadCompositionPayload_composition, secondState,
    Nat.add_sub_cancel_right, Nat.add_one_ne_zero, ↓reduceIte,
    lobCompositionAxiomBody, valid,
    lobCompositionAxiomFormula_correct, cantorToBitCode_of_formula]

theorem lobCompositionAxiomResult_sound (first second extra : Nat)
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound
      (lobCompositionAxiomResult (cantorPair first (cantorPair second extra))) := by
  by_cases zero : lobReadCompositionPayload first = 0
  · exact Or.inl (by simp [lobCompositionAxiomResult,
      cantorLeft_pair, zero])
  · by_cases zeroParameters : lobReadDataPayload second = 0
    · exact Or.inl (by simp [lobCompositionAxiomResult,
        cantorLeft_pair, cantorRight_pair, zeroParameters])
    · let raw := cantorLeft (lobReadDataPayload second - 1)
      cases decoded : PRCode.ofTree (cantorTreeOf raw) with
      | none =>
          have invalid : cantorPRCodeValid raw = false := by
            simp [cantorPRCodeValid_correct, decoded]
          exact Or.inl (by
            simp [lobCompositionAxiomResult, lobCompositionAxiomBody,
              cantorLeft_pair, cantorRight_pair, zeroParameters,
              show cantorLeft (lobReadDataPayload second - 1) = raw from rfl,
              invalid])
      | some outer =>
          have tree : cantorTreeOf raw = outer.toTree :=
            (PRCode.toTree_of_ofTree outer _ decoded).symm
          have code : raw = cantorEncode outer := by
            change raw = cantorTreeCode outer.toTree
            rw [← tree, cantorTreeCode_of]
          obtain ⟨argumentsCode, functionsCode, outputCode,
              firstCode, correct⟩ :=
            lobReadCompositionPayload_of_sound first firstSound zero
          obtain ⟨arguments, functions, output,
              argumentsEq, functionsEq, outputEq, composedEq⟩ := correct
          have matchingFirst : first =
              lobCompositionCode (cantorEncode arguments)
                (cantorEncode functions)
                (cantorEncode (functions.composed arguments)) + 1 := by
            rw [firstCode, argumentsEq, functionsEq, outputEq, composedEq]
          let arity := cantorRight (lobReadDataPayload second - 1)
          have matchingSecond : lobReadDataPayload second =
              cantorPair (cantorEncode outer) arity + 1 := by
            have paired := cantorPair_left_right
              (lobReadDataPayload second - 1)
            dsimp [raw] at code
            dsimp [arity]
            rw [code] at paired
            omega
          have result := lobCompositionAxiomResult_complete
            arguments functions outer arity first second extra
            matchingFirst matchingSecond
          exact Or.inr (Or.inl
            ⟨_, result, provable_axiom
              (.primitiveComposition outer functions arity arguments)⟩)

def lobShiftRawCode (cutoff source : Nat) : Nat :=
  match cantorTermShiftRaw cutoff source with
  | none => 0
  | some target => lobShiftCode cutoff source target + 1

theorem lobShiftRawCode_primrec : Primrec₂ lobShiftRawCode := by
  have raw : Primrec (fun input : Nat × Nat =>
      cantorTermShiftRaw input.1 input.2) := cantorTermShiftRaw_primrec
  have invalid : PrimrecPred (fun input : Nat × Nat =>
      cantorTermShiftRaw input.1 input.2 = none) :=
    Primrec.eq.comp raw (Primrec.const (none : Option Nat))
  have target : Primrec (fun input : Nat × Nat =>
      (cantorTermShiftRaw input.1 input.2).getD 0) :=
    Primrec.option_getD_default.comp raw
  have inner : Primrec (fun input : Nat × Nat =>
      cantorPair input.2 ((cantorTermShiftRaw input.1 input.2).getD 0)) :=
    cantorPair_primrec.comp Primrec.snd target
  have body : Primrec (fun input : Nat × Nat =>
      lobShiftCode input.1 input.2
        ((cantorTermShiftRaw input.1 input.2).getD 0) + 1) :=
    Primrec.succ.comp (cantorPair_primrec.comp (Primrec.const 2)
      (cantorPair_primrec.comp Primrec.fst inner))
  exact ((Primrec.ite invalid (Primrec.const 0) body).to₂).of_eq
    (fun cutoff source => by
      cases result : cantorTermShiftRaw cutoff source <;>
        simp [lobShiftRawCode, result, lobShiftCode])

theorem lobShiftRawCode_sound (cutoff source : Nat) :
    lobAuxJudgmentSound (lobShiftRawCode cutoff source) := by
  cases decoded : Term.ofTree (cantorTreeOf source) with
  | none =>
      have invalid := cantorTermShiftRaw_invalid cutoff source decoded
      simp [lobShiftRawCode, invalid, lobAuxJudgmentSound]
  | some term =>
      have tree : cantorTreeOf source = term.toTree :=
        (Term.toTree_of_ofTree term _ decoded).symm
      have sourceCode : source = term.cantorCode := by
        change source = cantorTreeCode term.toTree
        rw [← tree, cantorTreeCode_of]
      have shifted := cantorTermShiftRaw_correct_of_tree cutoff source term tree
      rw [lobShiftRawCode, shifted]
      refine Or.inr (Or.inr (Or.inr (Or.inl
        ⟨cutoff, source, _, rfl, term, sourceCode, ?_⟩)))
      rfl

theorem lobShiftRawCode_term (cutoff : Nat) (term : Term) :
    lobShiftRawCode cutoff term.cantorCode =
      lobShiftCode cutoff term.cantorCode
        (cantorTermShiftAt cutoff term).cantorCode + 1 := by
  have shifted := cantorTermShiftRaw_code cutoff term
  change cantorTermShiftRaw cutoff term.cantorCode =
    some (cantorTermShiftAt cutoff term).cantorCode at shifted
  simp [lobShiftRawCode, shifted]

def lobShiftDataResult (first : Nat) : Nat :=
  let payload := lobReadDataPayload first
  if payload = 0 then 0
  else lobShiftRawCode (cantorLeft (payload - 1)) (cantorRight (payload - 1))

theorem lobShiftDataResult_primrec : Primrec lobShiftDataResult := by
  have payload : Primrec lobReadDataPayload := lobReadDataPayload_primrec
  have previous : Primrec (fun first : Nat => lobReadDataPayload first - 1) :=
    Primrec.nat_sub.comp payload (Primrec.const 1)
  have cutoff : Primrec (fun first : Nat =>
      cantorLeft (lobReadDataPayload first - 1)) :=
    cantorLeft_primrec.comp previous
  have source : Primrec (fun first : Nat =>
      cantorRight (lobReadDataPayload first - 1)) :=
    cantorRight_primrec.comp previous
  have result : Primrec (fun first : Nat =>
      lobShiftRawCode (cantorLeft (lobReadDataPayload first - 1))
        (cantorRight (lobReadDataPayload first - 1))) :=
    lobShiftRawCode_primrec.comp cutoff source
  have zero : PrimrecPred (fun first : Nat => lobReadDataPayload first = 0) :=
    Primrec.eq.comp payload (Primrec.const 0)
  exact (Primrec.ite zero (Primrec.const 0) result).of_eq (fun _ => rfl)

theorem lobShiftDataResult_sound (first : Nat) :
    lobAuxJudgmentSound (lobShiftDataResult first) := by
  by_cases zero : lobReadDataPayload first = 0
  · exact Or.inl (by simp [lobShiftDataResult, zero])
  · simpa [lobShiftDataResult, zero] using
      lobShiftRawCode_sound (cantorLeft (lobReadDataPayload first - 1))
        (cantorRight (lobReadDataPayload first - 1))

theorem lobShiftDataResult_complete (cutoff : Nat) (term : Term) :
    lobShiftDataResult
        (lobDataCode (cantorPair cutoff term.cantorCode) + 1) =
      lobShiftCode cutoff term.cantorCode
        (cantorTermShiftAt cutoff term).cantorCode + 1 := by
  simp [lobShiftDataResult, lobReadDataPayload_data,
    cantorLeft_pair, cantorRight_pair, lobShiftRawCode_term]

def lobReadFormulaInstance (mode first : Nat) : Nat :=
  let payload := lobReadSubstitutionPayload first
  if payload = 0 then 0
  else if cantorLeft (payload - 1) = 0 then
    if cantorLeft (cantorRight (payload - 1)) = mode then
      if cantorLeft (cantorRight (cantorRight (payload - 1))) = 0 then
        payload
      else 0
    else 0
  else 0

theorem lobReadFormulaInstance_primrec : Primrec₂ lobReadFormulaInstance := by
  have payload : Primrec (fun input : Nat × Nat =>
      lobReadSubstitutionPayload input.2) :=
    lobReadSubstitutionPayload_primrec.comp Primrec.snd
  have raw : Primrec (fun input : Nat × Nat =>
      lobReadSubstitutionPayload input.2 - 1) :=
    Primrec.nat_sub.comp payload (Primrec.const 1)
  have sort : Primrec (fun input : Nat × Nat =>
      cantorLeft (lobReadSubstitutionPayload input.2 - 1)) :=
    cantorLeft_primrec.comp raw
  have recordedMode : Primrec (fun input : Nat × Nat =>
      cantorLeft (cantorRight (lobReadSubstitutionPayload input.2 - 1))) :=
    cantorLeft_primrec.comp (cantorRight_primrec.comp raw)
  have depth : Primrec (fun input : Nat × Nat =>
      cantorLeft (cantorRight (cantorRight
        (lobReadSubstitutionPayload input.2 - 1)))) :=
    cantorLeft_primrec.comp
      (cantorRight_primrec.comp (cantorRight_primrec.comp raw))
  have empty : PrimrecPred (fun input : Nat × Nat =>
      lobReadSubstitutionPayload input.2 = 0) :=
    Primrec.eq.comp payload (Primrec.const 0)
  have formula : PrimrecPred (fun input : Nat × Nat =>
      cantorLeft (lobReadSubstitutionPayload input.2 - 1) = 0) :=
    Primrec.eq.comp sort (Primrec.const 0)
  have sameMode : PrimrecPred (fun input : Nat × Nat =>
      cantorLeft (cantorRight (lobReadSubstitutionPayload input.2 - 1)) =
        input.1) := Primrec.eq.comp recordedMode Primrec.fst
  have initialDepth : PrimrecPred (fun input : Nat × Nat =>
      cantorLeft (cantorRight (cantorRight
        (lobReadSubstitutionPayload input.2 - 1))) = 0) :=
    Primrec.eq.comp depth (Primrec.const 0)
  exact ((Primrec.ite empty (Primrec.const 0)
    (Primrec.ite formula
      (Primrec.ite sameMode
        (Primrec.ite initialDepth payload (Primrec.const 0))
        (Primrec.const 0))
      (Primrec.const 0))).to₂).of_eq (fun _ _ => rfl)

theorem lobReadFormulaInstance_complete (mode term source target : Nat) :
    lobReadFormulaInstance mode
        (lobSubstitutionCode 0 mode 0 term source target + 1) =
      cantorPair 0 (cantorPair mode
        (cantorPair 0 (cantorPair term (cantorPair source target)))) + 1 := by
  simp [lobReadFormulaInstance, lobReadSubstitutionPayload_substitution,
    cantorLeft_pair, cantorRight_pair]

theorem lobReadFormulaInstance_of_sound (mode first : Nat)
    (firstSound : lobAuxJudgmentSound first)
    (accepted : lobReadFormulaInstance mode first ≠ 0) :
    ∃ term : Term, ∃ source target : Formula,
      first = lobSubstitutionCode 0 mode 0 term.cantorCode
        source.cantorCode target.cantorCode + 1 ∧
        target = source.substitute (lobSubstitutionReplacement mode 0 term) := by
  have payloadNonzero : lobReadSubstitutionPayload first ≠ 0 := by
    intro zero
    exact accepted (by simp [lobReadFormulaInstance, zero])
  obtain ⟨sort, recordedMode, depth, termCode, sourceCode, targetCode,
      firstCode, correct⟩ :=
    lobReadSubstitutionPayload_of_sound first firstSound payloadNonzero
  have formulaSort : sort = 0 := by
    by_contra mismatch
    exact accepted (by simp [lobReadFormulaInstance, firstCode,
      lobReadSubstitutionPayload_substitution, mismatch, cantorLeft_pair])
  have matchingMode : recordedMode = mode := by
    by_contra mismatch
    exact accepted (by simp [lobReadFormulaInstance, firstCode,
      lobReadSubstitutionPayload_substitution, formulaSort, mismatch,
      cantorLeft_pair, cantorRight_pair])
  have initialDepth : depth = 0 := by
    by_contra mismatch
    exact accepted (by simp [lobReadFormulaInstance, firstCode,
      lobReadSubstitutionPayload_substitution, formulaSort, matchingMode,
      mismatch, cantorLeft_pair, cantorRight_pair])
  obtain ⟨_, term, termCodeEq, cases⟩ := correct
  rcases cases with
    ⟨_, source, target, sourceCodeEq, targetCodeEq, substitution⟩ |
    ⟨otherSort, _, _, _, _, _⟩ | ⟨otherSort, _, _, _, _, _⟩
  · refine ⟨term, source, target, ?_, ?_⟩
    · rw [firstCode, formulaSort, matchingMode, initialDepth,
        termCodeEq, sourceCodeEq, targetCodeEq]
    · rw [← matchingMode, ← initialDepth]
      exact substitution
  · omega
  · omega

def lobUniversalEliminateFormula (payload : Nat) : Nat :=
  cantorImplicationCode
    (cantorUniversalFormulaCode (lobSubstitutionSource payload))
    (lobSubstitutionTarget payload)

theorem lobUniversalEliminateFormula_primrec :
    Primrec lobUniversalEliminateFormula :=
  (cantorImplicationCode_primrec.comp
    (cantorUniversalFormulaCode_primrec.comp
      lobSubstitutionSource_primrec)
    lobSubstitutionTarget_primrec).of_eq (fun _ => rfl)

theorem lobUniversalEliminateFormula_correct (source : Formula) (term : Term) :
    lobUniversalEliminateFormula
        (cantorPair 0 (cantorPair 0 (cantorPair 0
          (cantorPair term.cantorCode
            (cantorPair source.cantorCode (source.instantiate term).cantorCode))))) =
      (AxiomCode.universalEliminate source term).formula.cantorCode := by
  simp only [lobUniversalEliminateFormula, lobSubstitutionSource_code,
    lobSubstitutionTarget_code, cantorUniversalFormulaCode_correct,
    cantorImplicationCode_correct]
  rfl

def lobUniversalEliminateResult (first : Nat) : Nat :=
  let payload := lobReadFormulaInstance 0 first
  if payload = 0 then 0
  else lobTheoremCode
    (cantorToBitCode (lobUniversalEliminateFormula (payload - 1))) + 1

theorem lobUniversalEliminateResult_primrec :
    Primrec lobUniversalEliminateResult := by
  have payload : Primrec (fun first : Nat => lobReadFormulaInstance 0 first) :=
    lobReadFormulaInstance_primrec.comp (Primrec.const 0) Primrec.id
  have raw : Primrec (fun first : Nat =>
      lobReadFormulaInstance 0 first - 1) :=
    Primrec.nat_sub.comp payload (Primrec.const 1)
  have formula : Primrec (fun first : Nat =>
      lobUniversalEliminateFormula (lobReadFormulaInstance 0 first - 1)) :=
    lobUniversalEliminateFormula_primrec.comp raw
  have result : Primrec (fun first : Nat =>
      lobTheoremCode (cantorToBitCode
        (lobUniversalEliminateFormula (lobReadFormulaInstance 0 first - 1))) + 1) :=
    Primrec.succ.comp (lobTheoremCode_primrec.comp
      (cantorToBitCode_primrec.comp formula))
  have empty : PrimrecPred (fun first : Nat =>
      lobReadFormulaInstance 0 first = 0) :=
    Primrec.eq.comp payload (Primrec.const 0)
  exact (Primrec.ite empty (Primrec.const 0) result).of_eq (fun _ => rfl)

theorem lobUniversalEliminateResult_complete (source : Formula) (term : Term) :
    lobUniversalEliminateResult
        (lobSubstitutionCode 0 0 0 term.cantorCode
          source.cantorCode (source.instantiate term).cantorCode + 1) =
      lobTheoremCode (AxiomCode.universalEliminate source term).formula.code + 1 := by
  simp only [lobUniversalEliminateResult, lobReadFormulaInstance_complete,
    Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel_right,
    lobUniversalEliminateFormula_correct, cantorToBitCode_of_formula]

set_option maxHeartbeats 600000 in
theorem lobUniversalEliminateResult_sound (first : Nat)
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound (lobUniversalEliminateResult first) := by
  by_cases empty : lobReadFormulaInstance 0 first = 0
  · exact Or.inl (by simp [lobUniversalEliminateResult, empty])
  · obtain ⟨term, source, target, firstCode, correct⟩ :=
      lobReadFormulaInstance_of_sound 0 first firstSound empty
    have targetEq : target = source.instantiate term := by
      simpa [Formula.instantiate, lobSubstitutionReplacement_instantiate] using correct
    subst target
    rw [targetEq] at firstCode
    have result := lobUniversalEliminateResult_complete source term
    rw [← firstCode] at result
    exact Or.inr (Or.inl ⟨_, result,
      provable_axiom (.universalEliminate source term)⟩)

def lobSubstitutionTerm (payload : Nat) : Nat :=
  cantorLeft (cantorRight (cantorRight (cantorRight payload)))

theorem lobSubstitutionTerm_primrec : Primrec lobSubstitutionTerm :=
  (cantorLeft_primrec.comp (cantorRight_primrec.comp
    (cantorRight_primrec.comp cantorRight_primrec))).of_eq
      (fun _ => rfl)

theorem lobSubstitutionTerm_code
    (sort mode depth term source target : Nat) :
    lobSubstitutionTerm
        (cantorPair sort (cantorPair mode
          (cantorPair depth (cantorPair term (cantorPair source target))))) =
      term := by
  simp [lobSubstitutionTerm, cantorLeft_pair, cantorRight_pair]

def lobEqualitySubstitutionFormula (first second : Nat) : Nat :=
  cantorImplicationCode
    (cantorEqualCode (lobSubstitutionTerm first)
      (lobSubstitutionTerm second))
    (cantorImplicationCode (lobSubstitutionTarget first)
      (lobSubstitutionTarget second))

theorem lobEqualitySubstitutionFormula_primrec :
    Primrec₂ lobEqualitySubstitutionFormula := by
  exact ((cantorImplicationCode_primrec.comp
    (cantorEqualCode_primrec.comp
      (lobSubstitutionTerm_primrec.comp Primrec.fst)
      (lobSubstitutionTerm_primrec.comp Primrec.snd))
    (cantorImplicationCode_primrec.comp
      (lobSubstitutionTarget_primrec.comp Primrec.fst)
      (lobSubstitutionTarget_primrec.comp Primrec.snd))).to₂).of_eq
        (fun _ _ => rfl)

theorem lobEqualitySubstitutionFormula_correct (body : Formula)
    (first second : Term) :
    lobEqualitySubstitutionFormula
        (cantorPair 0 (cantorPair 0 (cantorPair 0
          (cantorPair first.cantorCode
            (cantorPair body.cantorCode (body.instantiate first).cantorCode)))))
        (cantorPair 0 (cantorPair 0 (cantorPair 0
          (cantorPair second.cantorCode
            (cantorPair body.cantorCode (body.instantiate second).cantorCode))))) =
      (AxiomCode.equalitySubstitution body first second).formula.cantorCode := by
  simp only [lobEqualitySubstitutionFormula, lobSubstitutionTerm_code,
    lobSubstitutionTarget_code, cantorEqualCode_correct,
    cantorImplicationCode_correct]
  rfl

def lobEqualitySubstitutionResult (first second : Nat) : Nat :=
  let left := lobReadFormulaInstance 0 first
  let right := lobReadFormulaInstance 0 second
  if left = 0 then 0
  else if right = 0 then 0
  else if lobSubstitutionSource (left - 1) =
      lobSubstitutionSource (right - 1) then
    lobTheoremCode (cantorToBitCode
      (lobEqualitySubstitutionFormula (left - 1) (right - 1))) + 1
  else 0

theorem lobEqualitySubstitutionResult_primrec :
    Primrec₂ lobEqualitySubstitutionResult := by
  have left : Primrec (fun input : Nat × Nat =>
      lobReadFormulaInstance 0 input.1) :=
    lobReadFormulaInstance_primrec.comp (Primrec.const 0) Primrec.fst
  have right : Primrec (fun input : Nat × Nat =>
      lobReadFormulaInstance 0 input.2) :=
    lobReadFormulaInstance_primrec.comp (Primrec.const 0) Primrec.snd
  have leftRaw : Primrec (fun input : Nat × Nat =>
      lobReadFormulaInstance 0 input.1 - 1) :=
    Primrec.nat_sub.comp left (Primrec.const 1)
  have rightRaw : Primrec (fun input : Nat × Nat =>
      lobReadFormulaInstance 0 input.2 - 1) :=
    Primrec.nat_sub.comp right (Primrec.const 1)
  have formula : Primrec (fun input : Nat × Nat =>
      lobEqualitySubstitutionFormula
        (lobReadFormulaInstance 0 input.1 - 1)
        (lobReadFormulaInstance 0 input.2 - 1)) :=
    lobEqualitySubstitutionFormula_primrec.comp leftRaw rightRaw
  have result : Primrec (fun input : Nat × Nat =>
      lobTheoremCode (cantorToBitCode
        (lobEqualitySubstitutionFormula
          (lobReadFormulaInstance 0 input.1 - 1)
          (lobReadFormulaInstance 0 input.2 - 1))) + 1) :=
    Primrec.succ.comp (lobTheoremCode_primrec.comp
      (cantorToBitCode_primrec.comp formula))
  have leftEmpty : PrimrecPred (fun input : Nat × Nat =>
      lobReadFormulaInstance 0 input.1 = 0) :=
    Primrec.eq.comp left (Primrec.const 0)
  have rightEmpty : PrimrecPred (fun input : Nat × Nat =>
      lobReadFormulaInstance 0 input.2 = 0) :=
    Primrec.eq.comp right (Primrec.const 0)
  have sameSource : PrimrecPred (fun input : Nat × Nat =>
      lobSubstitutionSource (lobReadFormulaInstance 0 input.1 - 1) =
        lobSubstitutionSource (lobReadFormulaInstance 0 input.2 - 1)) :=
    Primrec.eq.comp (lobSubstitutionSource_primrec.comp leftRaw)
      (lobSubstitutionSource_primrec.comp rightRaw)
  exact ((Primrec.ite leftEmpty (Primrec.const 0)
    (Primrec.ite rightEmpty (Primrec.const 0)
      (Primrec.ite sameSource result (Primrec.const 0)))).to₂).of_eq
        (fun _ _ => rfl)

theorem lobEqualitySubstitutionResult_complete (body : Formula)
    (first second : Term) :
    lobEqualitySubstitutionResult
        (lobSubstitutionCode 0 0 0 first.cantorCode
          body.cantorCode (body.instantiate first).cantorCode + 1)
        (lobSubstitutionCode 0 0 0 second.cantorCode
          body.cantorCode (body.instantiate second).cantorCode + 1) =
      lobTheoremCode
        (AxiomCode.equalitySubstitution body first second).formula.code + 1 := by
  simp only [lobEqualitySubstitutionResult, lobReadFormulaInstance_complete,
    Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel_right,
    lobSubstitutionSource_code, ite_true,
    lobEqualitySubstitutionFormula_correct, cantorToBitCode_of_formula]

theorem lobEqualitySubstitutionResult_sound (first second : Nat)
    (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second) :
    lobAuxJudgmentSound (lobEqualitySubstitutionResult first second) := by
  by_cases leftEmpty : lobReadFormulaInstance 0 first = 0
  · exact Or.inl (by simp [lobEqualitySubstitutionResult, leftEmpty])
  by_cases rightEmpty : lobReadFormulaInstance 0 second = 0
  · exact Or.inl (by simp [lobEqualitySubstitutionResult, leftEmpty, rightEmpty])
  by_cases sameSource :
      lobSubstitutionSource (lobReadFormulaInstance 0 first - 1) =
        lobSubstitutionSource (lobReadFormulaInstance 0 second - 1)
  · obtain ⟨firstTerm, body, firstTarget, firstCode, firstCorrect⟩ :=
      lobReadFormulaInstance_of_sound 0 first firstSound leftEmpty
    obtain ⟨secondTerm, otherBody, secondTarget, secondCode,
        secondCorrect⟩ :=
      lobReadFormulaInstance_of_sound 0 second secondSound rightEmpty
    have sameBody : body.cantorCode = otherBody.cantorCode := by
      simpa only [firstCode, secondCode, lobReadFormulaInstance_complete,
        Nat.add_sub_cancel_right, lobSubstitutionSource_code] using sameSource
    have bodyEq : body = otherBody := cantorEncode_injective sameBody
    subst otherBody
    have firstTargetEq : firstTarget = body.instantiate firstTerm := by
      simpa [Formula.instantiate, lobSubstitutionReplacement_instantiate]
        using firstCorrect
    have secondTargetEq : secondTarget = body.instantiate secondTerm := by
      simpa [Formula.instantiate, lobSubstitutionReplacement_instantiate]
        using secondCorrect
    rw [firstTargetEq] at firstCode
    rw [secondTargetEq] at secondCode
    have result :=
      lobEqualitySubstitutionResult_complete body firstTerm secondTerm
    rw [← firstCode, ← secondCode] at result
    exact Or.inr (Or.inl ⟨_, result,
      provable_axiom (.equalitySubstitution body firstTerm secondTerm)⟩)
  · exact Or.inl (by simp [lobEqualitySubstitutionResult,
      leftEmpty, rightEmpty, sameSource])

def lobInductionFormula (first second : Nat) : Nat :=
  let body := lobSubstitutionSource first
  let base := lobSubstitutionTarget first
  let step := lobSubstitutionTarget second
  cantorImplicationCode base
    (cantorImplicationCode
      (cantorUniversalFormulaCode (cantorImplicationCode body step))
      (cantorUniversalFormulaCode body))

theorem lobInductionFormula_primrec : Primrec₂ lobInductionFormula := by
  have body : Primrec (fun input : Nat × Nat =>
      lobSubstitutionSource input.1) :=
    lobSubstitutionSource_primrec.comp Primrec.fst
  have base : Primrec (fun input : Nat × Nat =>
      lobSubstitutionTarget input.1) :=
    lobSubstitutionTarget_primrec.comp Primrec.fst
  have step : Primrec (fun input : Nat × Nat =>
      lobSubstitutionTarget input.2) :=
    lobSubstitutionTarget_primrec.comp Primrec.snd
  have implication : Primrec (fun input : Nat × Nat =>
      cantorImplicationCode (lobSubstitutionSource input.1)
        (lobSubstitutionTarget input.2)) :=
    cantorImplicationCode_primrec.comp body step
  have allStep : Primrec (fun input : Nat × Nat =>
      cantorUniversalFormulaCode
        (cantorImplicationCode (lobSubstitutionSource input.1)
          (lobSubstitutionTarget input.2))) :=
    cantorUniversalFormulaCode_primrec.comp implication
  have allBody : Primrec (fun input : Nat × Nat =>
      cantorUniversalFormulaCode (lobSubstitutionSource input.1)) :=
    cantorUniversalFormulaCode_primrec.comp body
  have consequence : Primrec (fun input : Nat × Nat =>
      cantorImplicationCode
        (cantorUniversalFormulaCode
          (cantorImplicationCode (lobSubstitutionSource input.1)
            (lobSubstitutionTarget input.2)))
        (cantorUniversalFormulaCode (lobSubstitutionSource input.1))) :=
    cantorImplicationCode_primrec.comp allStep allBody
  exact ((cantorImplicationCode_primrec.comp base consequence).to₂).of_eq
    (fun _ _ => rfl)

theorem lobInductionFormula_correct (body : Formula) :
    lobInductionFormula
        (cantorPair 0 (cantorPair 0 (cantorPair 0
          (cantorPair Term.zero.cantorCode
            (cantorPair body.cantorCode (body.instantiate .zero).cantorCode)))))
        (cantorPair 0 (cantorPair 1 (cantorPair 0
          (cantorPair (Term.successor (.bound 0)).cantorCode
            (cantorPair body.cantorCode
              (body.substitute atSuccessor).cantorCode))))) =
      (AxiomCode.induction body).formula.cantorCode := by
  simp only [lobInductionFormula, lobSubstitutionSource_code,
    lobSubstitutionTarget_code, cantorImplicationCode_correct,
    cantorUniversalFormulaCode_correct]
  rfl

def lobInductionResult (first second : Nat) : Nat :=
  let left := lobReadFormulaInstance 0 first
  let right := lobReadFormulaInstance 1 second
  if left = 0 then 0
  else if right = 0 then 0
  else if lobSubstitutionSource (left - 1) =
      lobSubstitutionSource (right - 1) then
    if lobSubstitutionTerm (left - 1) = Term.zero.cantorCode then
      if lobSubstitutionTerm (right - 1) =
          (Term.successor (.bound 0)).cantorCode then
        lobTheoremCode (cantorToBitCode
          (lobInductionFormula (left - 1) (right - 1))) + 1
      else 0
    else 0
  else 0

theorem lobInductionResult_primrec : Primrec₂ lobInductionResult := by
  have left : Primrec (fun input : Nat × Nat =>
      lobReadFormulaInstance 0 input.1) :=
    lobReadFormulaInstance_primrec.comp (Primrec.const 0) Primrec.fst
  have right : Primrec (fun input : Nat × Nat =>
      lobReadFormulaInstance 1 input.2) :=
    lobReadFormulaInstance_primrec.comp (Primrec.const 1) Primrec.snd
  have leftRaw : Primrec (fun input : Nat × Nat =>
      lobReadFormulaInstance 0 input.1 - 1) :=
    Primrec.nat_sub.comp left (Primrec.const 1)
  have rightRaw : Primrec (fun input : Nat × Nat =>
      lobReadFormulaInstance 1 input.2 - 1) :=
    Primrec.nat_sub.comp right (Primrec.const 1)
  have formula : Primrec (fun input : Nat × Nat =>
      lobInductionFormula (lobReadFormulaInstance 0 input.1 - 1)
        (lobReadFormulaInstance 1 input.2 - 1)) :=
    lobInductionFormula_primrec.comp leftRaw rightRaw
  have result : Primrec (fun input : Nat × Nat =>
      lobTheoremCode (cantorToBitCode
        (lobInductionFormula (lobReadFormulaInstance 0 input.1 - 1)
          (lobReadFormulaInstance 1 input.2 - 1))) + 1) :=
    Primrec.succ.comp (lobTheoremCode_primrec.comp
      (cantorToBitCode_primrec.comp formula))
  have leftEmpty : PrimrecPred (fun input : Nat × Nat =>
      lobReadFormulaInstance 0 input.1 = 0) :=
    Primrec.eq.comp left (Primrec.const 0)
  have rightEmpty : PrimrecPred (fun input : Nat × Nat =>
      lobReadFormulaInstance 1 input.2 = 0) :=
    Primrec.eq.comp right (Primrec.const 0)
  have sameSource : PrimrecPred (fun input : Nat × Nat =>
      lobSubstitutionSource (lobReadFormulaInstance 0 input.1 - 1) =
        lobSubstitutionSource (lobReadFormulaInstance 1 input.2 - 1)) :=
    Primrec.eq.comp (lobSubstitutionSource_primrec.comp leftRaw)
      (lobSubstitutionSource_primrec.comp rightRaw)
  have zeroTerm : PrimrecPred (fun input : Nat × Nat =>
      lobSubstitutionTerm (lobReadFormulaInstance 0 input.1 - 1) =
        Term.zero.cantorCode) :=
    Primrec.eq.comp (lobSubstitutionTerm_primrec.comp leftRaw)
      (Primrec.const Term.zero.cantorCode)
  have successorTerm : PrimrecPred (fun input : Nat × Nat =>
      lobSubstitutionTerm (lobReadFormulaInstance 1 input.2 - 1) =
        (Term.successor (.bound 0)).cantorCode) :=
    Primrec.eq.comp (lobSubstitutionTerm_primrec.comp rightRaw)
      (Primrec.const (Term.successor (.bound 0)).cantorCode)
  exact ((Primrec.ite leftEmpty (Primrec.const 0)
    (Primrec.ite rightEmpty (Primrec.const 0)
      (Primrec.ite sameSource
        (Primrec.ite zeroTerm
          (Primrec.ite successorTerm result (Primrec.const 0))
          (Primrec.const 0))
        (Primrec.const 0)))).to₂).of_eq (fun _ _ => rfl)

theorem lobInductionResult_complete (body : Formula) :
    lobInductionResult
        (lobSubstitutionCode 0 0 0 Term.zero.cantorCode
          body.cantorCode (body.instantiate .zero).cantorCode + 1)
        (lobSubstitutionCode 0 1 0
          (Term.successor (.bound 0)).cantorCode body.cantorCode
          (body.substitute atSuccessor).cantorCode + 1) =
      lobTheoremCode (AxiomCode.induction body).formula.code + 1 := by
  simp only [lobInductionResult, lobReadFormulaInstance_complete,
    Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel_right,
    lobSubstitutionSource_code, lobSubstitutionTerm_code, ite_true,
    lobInductionFormula_correct, cantorToBitCode_of_formula]

theorem lobInductionResult_sound (first second : Nat)
    (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second) :
    lobAuxJudgmentSound (lobInductionResult first second) := by
  by_cases leftEmpty : lobReadFormulaInstance 0 first = 0
  · exact Or.inl (by simp [lobInductionResult, leftEmpty])
  by_cases rightEmpty : lobReadFormulaInstance 1 second = 0
  · exact Or.inl (by simp [lobInductionResult, leftEmpty, rightEmpty])
  by_cases sameSource :
      lobSubstitutionSource (lobReadFormulaInstance 0 first - 1) =
        lobSubstitutionSource (lobReadFormulaInstance 1 second - 1)
  swap
  · exact Or.inl (by simp [lobInductionResult,
      leftEmpty, rightEmpty, sameSource])
  by_cases zeroTerm :
      lobSubstitutionTerm (lobReadFormulaInstance 0 first - 1) =
        Term.zero.cantorCode
  swap
  · exact Or.inl (by simp [lobInductionResult,
      leftEmpty, rightEmpty, sameSource, zeroTerm])
  by_cases successorTerm :
      lobSubstitutionTerm (lobReadFormulaInstance 1 second - 1) =
        (Term.successor (.bound 0)).cantorCode
  swap
  · exact Or.inl (by simp [lobInductionResult,
      leftEmpty, rightEmpty, sameSource, zeroTerm, successorTerm])
  obtain ⟨firstTerm, body, firstTarget, firstCode, firstCorrect⟩ :=
    lobReadFormulaInstance_of_sound 0 first firstSound leftEmpty
  obtain ⟨secondTerm, otherBody, secondTarget, secondCode,
      secondCorrect⟩ :=
    lobReadFormulaInstance_of_sound 1 second secondSound rightEmpty
  have sameBody : body.cantorCode = otherBody.cantorCode := by
    simpa only [firstCode, secondCode, lobReadFormulaInstance_complete,
      Nat.add_sub_cancel_right, lobSubstitutionSource_code] using sameSource
  have bodyEq : body = otherBody := cantorEncode_injective sameBody
  subst otherBody
  have firstTermZero : firstTerm = .zero :=
    cantorEncode_injective (by
      simpa only [firstCode, lobReadFormulaInstance_complete,
        Nat.add_sub_cancel_right, lobSubstitutionTerm_code,
        Term.cantorCode] using zeroTerm)
  have secondTermSucc : secondTerm = .successor (.bound 0) :=
    cantorEncode_injective (by
      simpa only [secondCode, lobReadFormulaInstance_complete,
        Nat.add_sub_cancel_right, lobSubstitutionTerm_code,
        Term.cantorCode] using successorTerm)
  subst firstTerm
  subst secondTerm
  have firstTargetEq : firstTarget = body.instantiate .zero := by
    simpa [Formula.instantiate, lobSubstitutionReplacement_instantiate]
      using firstCorrect
  have secondTargetEq : secondTarget = body.substitute atSuccessor := by
    simpa [lobSubstitutionReplacement_induction] using secondCorrect
  rw [firstTargetEq] at firstCode
  rw [secondTargetEq] at secondCode
  have result := lobInductionResult_complete body
  rw [← firstCode, ← secondCode] at result
  exact Or.inr (Or.inl ⟨_, result, provable_axiom (.induction body)⟩)

def lobNullarySubstitutionResult (sort first : Nat) : Nat :=
  let payload := lobReadDataPayload first
  if payload = 0 then 0
  else
    let raw := payload - 1
    let mode := cantorLeft raw
    let depth := cantorLeft (cantorRight raw)
    let term := cantorRight (cantorRight raw)
    if mode < 2 then
      if cantorTermValid term then
        lobSubstitutionCode sort mode depth term 0 0 + 1
      else 0
    else 0

theorem lobNullarySubstitutionResult_primrec :
    Primrec₂ lobNullarySubstitutionResult := by
  have payload : Primrec (fun input : Nat × Nat =>
      lobReadDataPayload input.2) :=
    lobReadDataPayload_primrec.comp Primrec.snd
  have raw : Primrec (fun input : Nat × Nat =>
      lobReadDataPayload input.2 - 1) :=
    Primrec.nat_sub.comp payload (Primrec.const 1)
  have mode : Primrec (fun input : Nat × Nat =>
      cantorLeft (lobReadDataPayload input.2 - 1)) :=
    cantorLeft_primrec.comp raw
  have rawRight : Primrec (fun input : Nat × Nat =>
      cantorRight (lobReadDataPayload input.2 - 1)) :=
    cantorRight_primrec.comp raw
  have depth : Primrec (fun input : Nat × Nat =>
      cantorLeft (cantorRight (lobReadDataPayload input.2 - 1))) :=
    cantorLeft_primrec.comp rawRight
  have term : Primrec (fun input : Nat × Nat =>
      cantorRight (cantorRight (lobReadDataPayload input.2 - 1))) :=
    cantorRight_primrec.comp rawRight
  have parameters : Primrec (fun input : Nat × Nat =>
      cantorPair (cantorLeft (lobReadDataPayload input.2 - 1))
        (cantorPair (cantorLeft (cantorRight
          (lobReadDataPayload input.2 - 1)))
          (cantorPair (cantorRight (cantorRight
            (lobReadDataPayload input.2 - 1))) (cantorPair 0 0)))) :=
    cantorPair_primrec.comp mode
      (cantorPair_primrec.comp depth
        (cantorPair_primrec.comp term (Primrec.const (cantorPair 0 0))))
  have result : Primrec (fun input : Nat × Nat =>
      lobSubstitutionCode input.1
        (cantorLeft (lobReadDataPayload input.2 - 1))
        (cantorLeft (cantorRight (lobReadDataPayload input.2 - 1)))
        (cantorRight (cantorRight (lobReadDataPayload input.2 - 1))) 0 0 + 1) :=
    (Primrec.succ.comp (cantorPair_primrec.comp (Primrec.const 1)
      (cantorPair_primrec.comp Primrec.fst parameters))).of_eq
        (fun _ => rfl)
  have empty : PrimrecPred (fun input : Nat × Nat =>
      lobReadDataPayload input.2 = 0) :=
    Primrec.eq.comp payload (Primrec.const 0)
  have validMode : PrimrecPred (fun input : Nat × Nat =>
      cantorLeft (lobReadDataPayload input.2 - 1) < 2) :=
    Primrec.nat_lt.comp mode (Primrec.const 2)
  have validTerm : PrimrecPred (fun input : Nat × Nat =>
      cantorTermValid (cantorRight (cantorRight
        (lobReadDataPayload input.2 - 1))) = true) :=
    Primrec.eq.comp (cantorTermValid_primrec.comp term)
      (Primrec.const true)
  exact ((Primrec.ite empty (Primrec.const 0)
    (Primrec.ite validMode
      (Primrec.ite validTerm result (Primrec.const 0))
      (Primrec.const 0))).to₂).of_eq (fun _ _ => rfl)

theorem lobNullarySubstitutionResult_complete (sort mode depth : Nat)
    (term : Term) (validMode : mode ≤ 1) :
    lobNullarySubstitutionResult sort
        (lobDataCode (cantorPair mode
          (cantorPair depth term.cantorCode)) + 1) =
      lobSubstitutionCode sort mode depth term.cantorCode 0 0 + 1 := by
  have small : mode < 2 := by omega
  have validTerm : cantorTermValid term.cantorCode = true := by
    change cantorTermValid (cantorTreeCode term.toTree) = true
    simp [cantorTermValid_correct, cantorTreeOf_code, Term.ofTree_toTree]
  simp [lobNullarySubstitutionResult, lobReadDataPayload_data,
    cantorLeft_pair, cantorRight_pair, small, validTerm]

theorem lobNullarySubstitutionResult_sound (sort first : Nat)
    (validSort : sort ≤ 2) :
    lobAuxJudgmentSound (lobNullarySubstitutionResult sort first) := by
  by_cases empty : lobReadDataPayload first = 0
  · exact Or.inl (by simp [lobNullarySubstitutionResult, empty])
  let raw := lobReadDataPayload first - 1
  let mode := cantorLeft raw
  let depth := cantorLeft (cantorRight raw)
  let termCode := cantorRight (cantorRight raw)
  by_cases small : mode < 2
  · by_cases valid : cantorTermValid termCode = true
    · cases decoded : Term.ofTree (cantorTreeOf termCode) with
      | none => simp [cantorTermValid_correct, decoded] at valid
      | some term =>
          have canonical : termCode = term.cantorCode := by
            change termCode = cantorTreeCode term.toTree
            rw [Term.toTree_of_ofTree term _ decoded, cantorTreeCode_of]
          have modeValid : mode ≤ 1 := by omega
          have correct : lobSubstitutionCorrect sort mode depth termCode 0 0 := by
            rcases (show sort = 0 ∨ sort = 1 ∨ sort = 2 by omega) with
              rfl | rfl | rfl
            · have sourceCode : Formula.bottom.cantorCode = 0 := rfl
              have targetCode :
                  (Formula.bottom.substitute
                    (lobSubstitutionReplacement mode depth term)).cantorCode = 0 := rfl
              simpa only [canonical, sourceCode, targetCode] using
                lobSubstitutionCorrect_formula mode depth modeValid term .bottom
            · have sourceCode : Term.zero.cantorCode = 0 := rfl
              have targetCode :
                  (Term.zero.substitute
                    (lobSubstitutionReplacement mode depth term)).cantorCode = 0 := rfl
              simpa only [canonical, sourceCode, targetCode] using
                lobSubstitutionCorrect_term mode depth modeValid term .zero
            · have sourceCode : cantorEncode TermArgs.nil = 0 := rfl
              have targetCode : cantorEncode
                  (TermArgs.nil.substitute
                    (lobSubstitutionReplacement mode depth term)) = 0 := rfl
              simpa only [canonical, sourceCode, targetCode] using
                lobSubstitutionCorrect_arguments mode depth modeValid term .nil
          apply Or.inr; apply Or.inr; apply Or.inl
          refine ⟨sort, mode, depth, termCode, 0, 0, ?_, correct⟩
          simp [lobNullarySubstitutionResult, empty, raw, mode, depth,
            termCode, small, valid]
    · have invalid : cantorTermValid termCode = false := by
        cases check : cantorTermValid termCode <;> simp_all
      exact Or.inl (by simp [lobNullarySubstitutionResult,
        empty, raw, mode, termCode, small, invalid])
  · exact Or.inl (by simp [lobNullarySubstitutionResult,
      empty, raw, mode, small])

def lobBoundRawCode (index : Nat) : Nat :=
  cantorRawNodeCode 0 (2 * index)

theorem lobBoundRawCode_primrec : Primrec lobBoundRawCode := by
  have doubled : Primrec (fun index : Nat => 2 * index) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  exact (cantorRawNodeCode_primrec.comp (Primrec.const 0) doubled).of_eq
    (fun _ => rfl)

theorem lobBoundRawCode_correct (index : Nat) :
    lobBoundRawCode index = (Term.bound index).cantorCode := rfl

theorem lobBoundRawCode_index (index : Nat) :
    cantorRight (lobBoundRawCode index / 2) / 2 = index := by
  have half : lobBoundRawCode index / 2 = cantorPair 0 (2 * index) := by
    simp only [lobBoundRawCode, cantorRawNodeCode]
    omega
  rw [half, cantorRight_pair]
  omega

def lobBoundReplacementCode (mode depth termCode index : Nat) : Nat :=
  if index < depth then lobBoundRawCode index
  else if index = depth then termCode
  else if mode = 0 then lobBoundRawCode (index - 1)
  else lobBoundRawCode index

theorem lobBoundReplacementCode_primrec :
    Primrec (fun input : Nat × Nat × Nat × Nat =>
      lobBoundReplacementCode input.1 input.2.1 input.2.2.1
        input.2.2.2) := by
  have mode : Primrec (fun input : Nat × Nat × Nat × Nat =>
      input.1) := Primrec.fst
  have depth : Primrec (fun input : Nat × Nat × Nat × Nat =>
      input.2.1) := Primrec.fst.comp Primrec.snd
  have term : Primrec (fun input : Nat × Nat × Nat × Nat =>
      input.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have index : Primrec (fun input : Nat × Nat × Nat × Nat =>
      input.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have less : PrimrecPred (fun input : Nat × Nat × Nat × Nat =>
      input.2.2.2 < input.2.1) := Primrec.nat_lt.comp index depth
  have equal : PrimrecPred (fun input : Nat × Nat × Nat × Nat =>
      input.2.2.2 = input.2.1) := Primrec.eq.comp index depth
  have zeroMode : PrimrecPred (fun input : Nat × Nat × Nat × Nat =>
      input.1 = 0) := Primrec.eq.comp mode (Primrec.const 0)
  have bound : Primrec (fun input : Nat × Nat × Nat × Nat =>
      lobBoundRawCode input.2.2.2) := lobBoundRawCode_primrec.comp index
  have decremented : Primrec (fun input : Nat × Nat × Nat × Nat =>
      lobBoundRawCode (input.2.2.2 - 1)) :=
    lobBoundRawCode_primrec.comp
      (Primrec.nat_sub.comp index (Primrec.const 1))
  exact (Primrec.ite less bound
    (Primrec.ite equal term
      (Primrec.ite zeroMode decremented bound))).of_eq (fun _ => rfl)

theorem lobBoundReplacementCode_correct
    (mode depth : Nat) (term : Term) (index : Nat) :
    lobBoundReplacementCode mode depth term.cantorCode index =
      (lobSubstitutionReplacement mode depth term index).cantorCode := by
  unfold lobBoundReplacementCode lobSubstitutionReplacement
  split_ifs <;> simp only [lobBoundRawCode_correct]

def lobEdgeSort (raw : Nat) : Nat := cantorLeft raw
def lobEdgeMode (raw : Nat) : Nat := cantorLeft (cantorRight raw)
def lobEdgeDepth (raw : Nat) : Nat :=
  cantorLeft (cantorRight (cantorRight raw))
def lobEdgeTerm (raw : Nat) : Nat :=
  cantorLeft (cantorRight (cantorRight (cantorRight raw)))
def lobEdgeSource (raw : Nat) : Nat :=
  cantorRight (cantorRight (cantorRight (cantorRight raw)))
def lobEdgeIndex (raw : Nat) : Nat :=
  cantorRight (lobEdgeSource raw / 2) / 2

def lobEdgeData (sort mode depth term source : Nat) : Nat :=
  cantorPair sort (cantorPair mode
    (cantorPair depth (cantorPair term source)))

theorem lobEdgeSort_primrec : Primrec lobEdgeSort := cantorLeft_primrec
theorem lobEdgeMode_primrec : Primrec lobEdgeMode :=
  cantorLeft_primrec.comp cantorRight_primrec
theorem lobEdgeDepth_primrec : Primrec lobEdgeDepth :=
  cantorLeft_primrec.comp
    (cantorRight_primrec.comp cantorRight_primrec)
theorem lobEdgeTerm_primrec : Primrec lobEdgeTerm :=
  cantorLeft_primrec.comp
    (cantorRight_primrec.comp
      (cantorRight_primrec.comp cantorRight_primrec))
theorem lobEdgeSource_primrec : Primrec lobEdgeSource :=
  cantorRight_primrec.comp
    (cantorRight_primrec.comp
      (cantorRight_primrec.comp cantorRight_primrec))
theorem lobEdgeIndex_primrec : Primrec lobEdgeIndex := by
  have half : Primrec (fun raw : Nat => lobEdgeSource raw / 2) :=
    Primrec.nat_div.comp lobEdgeSource_primrec (Primrec.const 2)
  exact (Primrec.nat_div.comp (cantorRight_primrec.comp half)
    (Primrec.const 2)).of_eq (fun _ => rfl)

def lobEdgeRaw (raw : Nat) : Nat :=
  if lobEdgeSource raw = 0 then
    if lobEdgeSort raw < 3 then
      lobNullarySubstitutionResult (lobEdgeSort raw)
        (lobDataCode (cantorPair (lobEdgeMode raw)
          (cantorPair (lobEdgeDepth raw) (lobEdgeTerm raw))) + 1)
    else 0
  else if lobEdgeSort raw = 1 then
    if lobEdgeMode raw < 2 then
      if cantorTermValid (lobEdgeTerm raw) then
        if lobBoundRawCode (lobEdgeIndex raw) = lobEdgeSource raw then
          lobSubstitutionCode 1 (lobEdgeMode raw) (lobEdgeDepth raw)
            (lobEdgeTerm raw) (lobEdgeSource raw)
            (lobBoundReplacementCode (lobEdgeMode raw)
              (lobEdgeDepth raw) (lobEdgeTerm raw) (lobEdgeIndex raw)) + 1
        else 0
      else 0
    else 0
  else 0

theorem lobEdgeRaw_primrec : Primrec lobEdgeRaw := by
  have sort : Primrec lobEdgeSort := lobEdgeSort_primrec
  have mode : Primrec lobEdgeMode := lobEdgeMode_primrec
  have depth : Primrec lobEdgeDepth := lobEdgeDepth_primrec
  have term : Primrec lobEdgeTerm := lobEdgeTerm_primrec
  have source : Primrec lobEdgeSource := lobEdgeSource_primrec
  have index : Primrec lobEdgeIndex := lobEdgeIndex_primrec
  have data : Primrec (fun raw : Nat =>
      lobDataCode (cantorPair (lobEdgeMode raw)
        (cantorPair (lobEdgeDepth raw) (lobEdgeTerm raw))) + 1) :=
    Primrec.succ.comp (lobDataCode_primrec.comp
      (cantorPair_primrec.comp mode
        (cantorPair_primrec.comp depth term)))
  have nullary : Primrec (fun raw : Nat =>
      lobNullarySubstitutionResult (lobEdgeSort raw)
        (lobDataCode (cantorPair (lobEdgeMode raw)
          (cantorPair (lobEdgeDepth raw) (lobEdgeTerm raw))) + 1)) :=
    lobNullarySubstitutionResult_primrec.comp sort data
  have replacement : Primrec (fun raw : Nat =>
      lobBoundReplacementCode (lobEdgeMode raw)
        (lobEdgeDepth raw) (lobEdgeTerm raw) (lobEdgeIndex raw)) :=
    (lobBoundReplacementCode_primrec.comp
      (Primrec.pair mode (Primrec.pair depth
        (Primrec.pair term index)))).of_eq (fun _ => rfl)
  have boundCode : Primrec (fun raw : Nat =>
      lobSubstitutionCode 1 (lobEdgeMode raw) (lobEdgeDepth raw)
        (lobEdgeTerm raw) (lobEdgeSource raw)
        (lobBoundReplacementCode (lobEdgeMode raw)
          (lobEdgeDepth raw) (lobEdgeTerm raw) (lobEdgeIndex raw)) + 1) :=
    Primrec.succ.comp (lobSubstitutionCode_primrec_comp
      (Primrec.const 1) mode depth term source replacement)
  have sourceZero : PrimrecPred (fun raw : Nat => lobEdgeSource raw = 0) :=
    Primrec.eq.comp source (Primrec.const 0)
  have smallSort : PrimrecPred (fun raw : Nat => lobEdgeSort raw < 3) :=
    Primrec.nat_lt.comp sort (Primrec.const 3)
  have termSort : PrimrecPred (fun raw : Nat => lobEdgeSort raw = 1) :=
    Primrec.eq.comp sort (Primrec.const 1)
  have smallMode : PrimrecPred (fun raw : Nat => lobEdgeMode raw < 2) :=
    Primrec.nat_lt.comp mode (Primrec.const 2)
  have termValid : PrimrecPred (fun raw : Nat =>
      cantorTermValid (lobEdgeTerm raw) = true) :=
    Primrec.eq.comp (cantorTermValid_primrec.comp term)
      (Primrec.const true)
  have matched : PrimrecPred (fun raw : Nat =>
      lobBoundRawCode (lobEdgeIndex raw) = lobEdgeSource raw) :=
    Primrec.eq.comp (lobBoundRawCode_primrec.comp index) source
  exact (Primrec.ite sourceZero
    (Primrec.ite smallSort nullary (Primrec.const 0))
    (Primrec.ite termSort
      (Primrec.ite smallMode
        (Primrec.ite termValid
          (Primrec.ite matched boundCode (Primrec.const 0))
          (Primrec.const 0))
        (Primrec.const 0))
      (Primrec.const 0))).of_eq (fun _ => rfl)

theorem lobEdgeRaw_sound (raw : Nat) :
    lobAuxJudgmentSound (lobEdgeRaw raw) := by
  by_cases sourceZero : lobEdgeSource raw = 0
  · by_cases smallSort : lobEdgeSort raw < 3
    · simpa only [lobEdgeRaw, sourceZero, smallSort, ↓reduceIte] using
        lobNullarySubstitutionResult_sound (lobEdgeSort raw)
          (lobDataCode (cantorPair (lobEdgeMode raw)
            (cantorPair (lobEdgeDepth raw) (lobEdgeTerm raw))) + 1)
          (by omega)
    · exact Or.inl (by simp [lobEdgeRaw, sourceZero, smallSort])
  · by_cases termSort : lobEdgeSort raw = 1
    · by_cases smallMode : lobEdgeMode raw < 2
      · by_cases validTerm : cantorTermValid (lobEdgeTerm raw) = true
        · by_cases matched :
            lobBoundRawCode (lobEdgeIndex raw) = lobEdgeSource raw
          · cases decoded : Term.ofTree (cantorTreeOf (lobEdgeTerm raw)) with
            | none => simp [cantorTermValid_correct, decoded] at validTerm
            | some term =>
                have canonical : lobEdgeTerm raw = term.cantorCode := by
                  change lobEdgeTerm raw = cantorTreeCode term.toTree
                  rw [Term.toTree_of_ofTree term _ decoded, cantorTreeCode_of]
                have sourceCode : lobEdgeSource raw =
                    (Term.bound (lobEdgeIndex raw)).cantorCode := by
                  rw [← lobBoundRawCode_correct]
                  exact matched.symm
                have targetCode :
                    lobBoundReplacementCode (lobEdgeMode raw)
                      (lobEdgeDepth raw) (lobEdgeTerm raw) (lobEdgeIndex raw) =
                    ((Term.bound (lobEdgeIndex raw)).substitute
                      (lobSubstitutionReplacement (lobEdgeMode raw)
                        (lobEdgeDepth raw) term)).cantorCode := by
                  rw [canonical]
                  exact lobBoundReplacementCode_correct _ _ term _
                have correct :
                    lobSubstitutionCorrect 1 (lobEdgeMode raw)
                      (lobEdgeDepth raw) (lobEdgeTerm raw) (lobEdgeSource raw)
                      (lobBoundReplacementCode (lobEdgeMode raw)
                        (lobEdgeDepth raw) (lobEdgeTerm raw)
                        (lobEdgeIndex raw)) := by
                  have base := lobSubstitutionCorrect_term
                    (lobEdgeMode raw) (lobEdgeDepth raw) (by omega)
                    term (.bound (lobEdgeIndex raw))
                  rw [← canonical, ← sourceCode, ← targetCode] at base
                  exact base
                apply Or.inr; apply Or.inr; apply Or.inl
                refine ⟨1, lobEdgeMode raw, lobEdgeDepth raw,
                  lobEdgeTerm raw, lobEdgeSource raw,
                  lobBoundReplacementCode (lobEdgeMode raw)
                    (lobEdgeDepth raw) (lobEdgeTerm raw)
                    (lobEdgeIndex raw), ?_, correct⟩
                simp [lobEdgeRaw, sourceZero, termSort, smallMode,
                  validTerm, matched]
          · exact Or.inl (by simp [lobEdgeRaw, sourceZero,
              termSort, smallMode, validTerm, matched])
        · have invalid : cantorTermValid (lobEdgeTerm raw) = false := by
            cases check : cantorTermValid (lobEdgeTerm raw) <;> simp_all
          exact Or.inl (by simp [lobEdgeRaw, sourceZero,
            termSort, smallMode, invalid])
      · exact Or.inl (by simp [lobEdgeRaw, sourceZero,
          termSort, smallMode])
    · exact Or.inl (by simp [lobEdgeRaw, sourceZero, termSort])

def lobEdgeSubstitutionResult (first : Nat) : Nat :=
  let payload := lobReadDataPayload first
  if payload = 0 then 0 else lobEdgeRaw (payload - 1)

theorem lobEdgeSubstitutionResult_primrec :
    Primrec lobEdgeSubstitutionResult := by
  have payload : Primrec lobReadDataPayload := lobReadDataPayload_primrec
  have empty : PrimrecPred (fun first : Nat =>
      lobReadDataPayload first = 0) :=
    Primrec.eq.comp payload (Primrec.const 0)
  have result : Primrec (fun first : Nat =>
      lobEdgeRaw (lobReadDataPayload first - 1)) :=
    lobEdgeRaw_primrec.comp
      (Primrec.nat_sub.comp payload (Primrec.const 1))
  exact (Primrec.ite empty (Primrec.const 0) result).of_eq (fun _ => rfl)

theorem lobEdgeSubstitutionResult_sound (first : Nat) :
    lobAuxJudgmentSound (lobEdgeSubstitutionResult first) := by
  by_cases empty : lobReadDataPayload first = 0
  · exact Or.inl (by simp [lobEdgeSubstitutionResult, empty])
  · simpa only [lobEdgeSubstitutionResult, empty, ↓reduceIte] using
      lobEdgeRaw_sound (lobReadDataPayload first - 1)

theorem lobEdgeSubstitutionResult_nullary_complete
    (sort mode depth : Nat) (term : Term)
    (validSort : sort ≤ 2) (validMode : mode ≤ 1) :
    lobEdgeSubstitutionResult
        (lobDataCode (lobEdgeData sort mode depth term.cantorCode 0) + 1) =
      lobSubstitutionCode sort mode depth term.cantorCode 0 0 + 1 := by
  have smallSort : sort < 3 := by omega
  simp only [lobEdgeSubstitutionResult, lobReadDataPayload_data,
    Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel_right]
  simpa only [lobEdgeRaw, lobEdgeData, lobEdgeSource, lobEdgeSort,
    lobEdgeMode, lobEdgeDepth, lobEdgeTerm, cantorRight_pair,
    cantorLeft_pair, smallSort, ↓reduceIte] using
      lobNullarySubstitutionResult_complete sort mode depth term validMode

theorem lobEdgeSubstitutionResult_bound_complete
    (mode depth : Nat) (term : Term) (index : Nat)
    (validMode : mode ≤ 1) :
    lobEdgeSubstitutionResult
        (lobDataCode (lobEdgeData 1 mode depth term.cantorCode
          (Term.bound index).cantorCode) + 1) =
      lobSubstitutionCode 1 mode depth term.cantorCode
        (Term.bound index).cantorCode
        (lobSubstitutionReplacement mode depth term index).cantorCode + 1 := by
  have bound : (Term.bound index).cantorCode = lobBoundRawCode index :=
    (lobBoundRawCode_correct index).symm
  have nonzero : (Term.bound index).cantorCode ≠ 0 := by
    rw [bound]
    simp [lobBoundRawCode, cantorRawNodeCode]
  have smallMode : mode < 2 := by omega
  have validTerm : cantorTermValid term.cantorCode = true := by
    change cantorTermValid (cantorTreeCode term.toTree) = true
    simp [cantorTermValid_correct, cantorTreeOf_code, Term.ofTree_toTree]
  have recovered :
      cantorRight ((Term.bound index).cantorCode / 2) / 2 = index := by
    rw [bound]
    exact lobBoundRawCode_index index
  simp only [lobEdgeSubstitutionResult, lobReadDataPayload_data,
    Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel_right,
    lobEdgeRaw, lobEdgeData, lobEdgeSource, lobEdgeSort, lobEdgeMode,
    lobEdgeDepth, lobEdgeTerm, lobEdgeIndex, cantorRight_pair,
    cantorLeft_pair, nonzero, smallMode, validTerm, recovered,
    lobBoundRawCode_correct, lobBoundReplacementCode_correct]

def lobSuccessorSubstitutionResult (first : Nat) : Nat :=
  let payload := lobReadSubstitutionPayload first
  if payload = 0 then 0
  else
    let raw := payload - 1
    if cantorLeft raw = 1 then
      lobSubstitutionCode 1
        (cantorLeft (cantorRight raw))
        (cantorLeft (cantorRight (cantorRight raw)))
        (cantorLeft (cantorRight (cantorRight (cantorRight raw))))
        (cantorRawNodeCode 2 (lobSubstitutionSource raw))
        (cantorRawNodeCode 2 (lobSubstitutionTarget raw)) + 1
    else 0

theorem lobSuccessorSubstitutionResult_primrec :
    Primrec lobSuccessorSubstitutionResult := by
  have payload : Primrec lobReadSubstitutionPayload :=
    lobReadSubstitutionPayload_primrec
  have raw : Primrec (fun first : Nat =>
      lobReadSubstitutionPayload first - 1) :=
    Primrec.nat_sub.comp payload (Primrec.const 1)
  have tail : Primrec (fun first : Nat =>
      cantorRight (lobReadSubstitutionPayload first - 1)) :=
    cantorRight_primrec.comp raw
  have remaining : Primrec (fun first : Nat =>
      cantorRight (cantorRight (lobReadSubstitutionPayload first - 1))) :=
    cantorRight_primrec.comp tail
  have parameters : Primrec (fun first : Nat =>
      cantorRight (cantorRight (cantorRight
        (lobReadSubstitutionPayload first - 1)))) :=
    cantorRight_primrec.comp remaining
  have mode : Primrec (fun first : Nat =>
      cantorLeft (cantorRight (lobReadSubstitutionPayload first - 1))) :=
    cantorLeft_primrec.comp tail
  have depth : Primrec (fun first : Nat =>
      cantorLeft (cantorRight (cantorRight
        (lobReadSubstitutionPayload first - 1)))) :=
    cantorLeft_primrec.comp remaining
  have term : Primrec (fun first : Nat =>
      cantorLeft (cantorRight (cantorRight (cantorRight
        (lobReadSubstitutionPayload first - 1))))) :=
    cantorLeft_primrec.comp parameters
  have source : Primrec (fun first : Nat =>
      cantorRawNodeCode 2
        (lobSubstitutionSource (lobReadSubstitutionPayload first - 1))) :=
    cantorRawNodeCode_primrec.comp (Primrec.const 2)
      (lobSubstitutionSource_primrec.comp raw)
  have target : Primrec (fun first : Nat =>
      cantorRawNodeCode 2
        (lobSubstitutionTarget (lobReadSubstitutionPayload first - 1))) :=
    cantorRawNodeCode_primrec.comp (Primrec.const 2)
      (lobSubstitutionTarget_primrec.comp raw)
  have parts : Primrec (fun first : Nat =>
      cantorPair
        (cantorRawNodeCode 2
          (lobSubstitutionSource (lobReadSubstitutionPayload first - 1)))
        (cantorRawNodeCode 2
          (lobSubstitutionTarget (lobReadSubstitutionPayload first - 1)))) :=
    cantorPair_primrec.comp source target
  have body : Primrec (fun first : Nat =>
      lobSubstitutionCode 1
        (cantorLeft (cantorRight (lobReadSubstitutionPayload first - 1)))
        (cantorLeft (cantorRight (cantorRight
          (lobReadSubstitutionPayload first - 1))))
        (cantorLeft (cantorRight (cantorRight (cantorRight
          (lobReadSubstitutionPayload first - 1)))))
        (cantorRawNodeCode 2
          (lobSubstitutionSource (lobReadSubstitutionPayload first - 1)))
        (cantorRawNodeCode 2
          (lobSubstitutionTarget (lobReadSubstitutionPayload first - 1))) + 1) :=
    (Primrec.succ.comp (cantorPair_primrec.comp (Primrec.const 1)
      (cantorPair_primrec.comp (Primrec.const 1)
        (cantorPair_primrec.comp mode
          (cantorPair_primrec.comp depth
            (cantorPair_primrec.comp term parts)))))).of_eq (fun _ => rfl)
  have empty : PrimrecPred (fun first : Nat =>
      lobReadSubstitutionPayload first = 0) :=
    Primrec.eq.comp payload (Primrec.const 0)
  have termSort : PrimrecPred (fun first : Nat =>
      cantorLeft (lobReadSubstitutionPayload first - 1) = 1) :=
    Primrec.eq.comp (cantorLeft_primrec.comp raw) (Primrec.const 1)
  exact (Primrec.ite empty (Primrec.const 0)
    (Primrec.ite termSort body (Primrec.const 0))).of_eq (fun _ => rfl)

theorem lobSuccessorRaw_correct (term : Term) :
    cantorRawNodeCode 2 term.cantorCode =
      (Term.successor term).cantorCode := by
  change cantorRawNodeCode 2 (cantorTreeCode term.toTree) =
    cantorTreeCode (.node (.leaf 1) term.toTree)
  rfl

theorem lobSuccessorSubstitutionResult_complete
    (mode depth : Nat) (term source target : Term) :
    lobSuccessorSubstitutionResult
        (lobSubstitutionCode 1 mode depth term.cantorCode
          source.cantorCode target.cantorCode + 1) =
      lobSubstitutionCode 1 mode depth term.cantorCode
        (Term.successor source).cantorCode
        (Term.successor target).cantorCode + 1 := by
  simp [lobSuccessorSubstitutionResult,
    lobReadSubstitutionPayload_substitution, cantorLeft_pair,
    cantorRight_pair, lobSubstitutionSource_code,
    lobSubstitutionTarget_code, lobSuccessorRaw_correct]

def lobBinaryConstructorTag (kind : Nat) : Nat :=
  if kind = 1 then 4 else if kind = 2 then 6
  else if kind = 4 then 0 else 2

theorem lobBinaryConstructorTag_primrec :
    Primrec lobBinaryConstructorTag := by
  have isAddition : PrimrecPred (fun kind : Nat => kind = 1) :=
    Primrec.eq.comp Primrec.id (Primrec.const 1)
  have isMultiplication : PrimrecPred (fun kind : Nat => kind = 2) :=
    Primrec.eq.comp Primrec.id (Primrec.const 2)
  have isEquality : PrimrecPred (fun kind : Nat => kind = 4) :=
    Primrec.eq.comp Primrec.id (Primrec.const 4)
  exact (Primrec.ite isAddition (Primrec.const 4)
    (Primrec.ite isMultiplication (Primrec.const 6)
      (Primrec.ite isEquality (Primrec.const 0)
        (Primrec.const 2)))).of_eq (fun _ => rfl)

def lobBinaryConstructorCode (kind left right : Nat) : Nat :=
  let body := cantorRawNodeCode left right
  if kind = 3 then body
  else cantorRawNodeCode (lobBinaryConstructorTag kind) body

theorem lobBinaryConstructorCode_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinaryConstructorCode input.1 input.2.1 input.2.2) := by
  have body : Primrec (fun input : Nat × Nat × Nat =>
      cantorRawNodeCode input.2.1 input.2.2) :=
    cantorRawNodeCode_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  have tag : Primrec (fun input : Nat × Nat × Nat =>
      lobBinaryConstructorTag input.1) :=
    lobBinaryConstructorTag_primrec.comp Primrec.fst
  have node : Primrec (fun input : Nat × Nat × Nat =>
      cantorRawNodeCode (lobBinaryConstructorTag input.1)
        (cantorRawNodeCode input.2.1 input.2.2)) :=
    cantorRawNodeCode_primrec.comp tag body
  have isCons : PrimrecPred (fun input : Nat × Nat × Nat =>
      input.1 = 3) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 3)
  exact (Primrec.ite isCons body node).of_eq (fun _ => rfl)

theorem lobBinaryConstructorCode_add (first second : Term) :
    lobBinaryConstructorCode 1 first.cantorCode second.cantorCode =
      (Term.add first second).cantorCode := rfl

theorem lobBinaryConstructorCode_multiply (first second : Term) :
    lobBinaryConstructorCode 2 first.cantorCode second.cantorCode =
      (Term.multiply first second).cantorCode := rfl

theorem lobBinaryConstructorCode_cons (first : Term) (second : TermArgs) :
    lobBinaryConstructorCode 3 first.cantorCode (cantorEncode second) =
      cantorEncode (TermArgs.cons first second) := rfl

theorem lobBinaryConstructorCode_equal (first second : Term) :
    lobBinaryConstructorCode 4 first.cantorCode second.cantorCode =
      (Formula.equal first second).cantorCode := rfl

theorem lobBinaryConstructorCode_implies (first second : Formula) :
    lobBinaryConstructorCode 5 first.cantorCode second.cantorCode =
      (Formula.implies first second).cantorCode := rfl

def lobBinaryFirstSort (kind : Nat) : Nat :=
  if kind = 5 then 0 else 1

def lobBinarySecondSort (kind : Nat) : Nat :=
  if kind = 3 then 2 else if kind = 5 then 0 else 1

def lobBinaryOutputSort (kind : Nat) : Nat :=
  if kind = 3 then 2 else if kind = 4 then 0
  else if kind = 5 then 0 else 1

theorem lobBinaryFirstSort_primrec : Primrec lobBinaryFirstSort := by
  have matched : PrimrecPred (fun kind : Nat => kind = 5) :=
    Primrec.eq.comp Primrec.id (Primrec.const 5)
  exact (Primrec.ite matched (Primrec.const 0)
    (Primrec.const 1)).of_eq (fun _ => rfl)

theorem lobBinarySecondSort_primrec : Primrec lobBinarySecondSort := by
  have isCons : PrimrecPred (fun kind : Nat => kind = 3) :=
    Primrec.eq.comp Primrec.id (Primrec.const 3)
  have isImplication : PrimrecPred (fun kind : Nat => kind = 5) :=
    Primrec.eq.comp Primrec.id (Primrec.const 5)
  exact (Primrec.ite isCons (Primrec.const 2)
    (Primrec.ite isImplication (Primrec.const 0)
      (Primrec.const 1))).of_eq (fun _ => rfl)

theorem lobBinaryOutputSort_primrec : Primrec lobBinaryOutputSort := by
  have isCons : PrimrecPred (fun kind : Nat => kind = 3) :=
    Primrec.eq.comp Primrec.id (Primrec.const 3)
  have isEquality : PrimrecPred (fun kind : Nat => kind = 4) :=
    Primrec.eq.comp Primrec.id (Primrec.const 4)
  have isImplication : PrimrecPred (fun kind : Nat => kind = 5) :=
    Primrec.eq.comp Primrec.id (Primrec.const 5)
  exact (Primrec.ite isCons (Primrec.const 2)
    (Primrec.ite isEquality (Primrec.const 0)
      (Primrec.ite isImplication (Primrec.const 0)
        (Primrec.const 1)))).of_eq (fun _ => rfl)

def lobBinarySourceTargetPair (kind firstRaw secondRaw : Nat) : Nat :=
  cantorPair
    (lobBinaryConstructorCode kind
      (lobSubstitutionSource firstRaw) (lobSubstitutionSource secondRaw))
    (lobBinaryConstructorCode kind
      (lobSubstitutionTarget firstRaw) (lobSubstitutionTarget secondRaw))

theorem lobBinarySourceCode_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinaryConstructorCode input.1
        (lobSubstitutionSource input.2.1)
        (lobSubstitutionSource input.2.2)) := by
  have kind : Primrec (fun input : Nat × Nat × Nat => input.1) :=
    Primrec.fst
  have firstRaw : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  have secondRaw : Primrec (fun input : Nat × Nat × Nat => input.2.2) :=
    Primrec.snd.comp Primrec.snd
  exact lobBinaryConstructorCode_primrec.comp
    (Primrec.pair kind
      (Primrec.pair (lobSubstitutionSource_primrec.comp firstRaw)
        (lobSubstitutionSource_primrec.comp secondRaw)))

theorem lobBinaryTargetCode_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinaryConstructorCode input.1
        (lobSubstitutionTarget input.2.1)
        (lobSubstitutionTarget input.2.2)) := by
  have kind : Primrec (fun input : Nat × Nat × Nat => input.1) :=
    Primrec.fst
  have firstRaw : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  have secondRaw : Primrec (fun input : Nat × Nat × Nat => input.2.2) :=
    Primrec.snd.comp Primrec.snd
  exact lobBinaryConstructorCode_primrec.comp
    (Primrec.pair kind
      (Primrec.pair (lobSubstitutionTarget_primrec.comp firstRaw)
        (lobSubstitutionTarget_primrec.comp secondRaw)))

theorem lobBinarySourceTargetPair_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinarySourceTargetPair input.1 input.2.1 input.2.2) :=
  (cantorPair_primrec.comp lobBinarySourceCode_primrec
    lobBinaryTargetCode_primrec).of_eq (fun _ => rfl)

def lobBinaryTermPair (kind firstRaw secondRaw : Nat) : Nat :=
  cantorPair (lobEdgeTerm firstRaw)
    (lobBinarySourceTargetPair kind firstRaw secondRaw)

theorem lobBinaryTermPair_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinaryTermPair input.1 input.2.1 input.2.2) := by
  have firstRaw : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  exact (cantorPair_primrec.comp (lobEdgeTerm_primrec.comp firstRaw)
    lobBinarySourceTargetPair_primrec).of_eq (fun _ => rfl)

def lobBinaryDepthPair (kind firstRaw secondRaw : Nat) : Nat :=
  cantorPair (lobEdgeDepth firstRaw)
    (lobBinaryTermPair kind firstRaw secondRaw)

theorem lobBinaryDepthPair_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinaryDepthPair input.1 input.2.1 input.2.2) := by
  have firstRaw : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  exact (cantorPair_primrec.comp (lobEdgeDepth_primrec.comp firstRaw)
    lobBinaryTermPair_primrec).of_eq (fun _ => rfl)

def lobBinaryModePair (kind firstRaw secondRaw : Nat) : Nat :=
  cantorPair (lobEdgeMode firstRaw)
    (lobBinaryDepthPair kind firstRaw secondRaw)

theorem lobBinaryModePair_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinaryModePair input.1 input.2.1 input.2.2) := by
  have firstRaw : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  exact (cantorPair_primrec.comp (lobEdgeMode_primrec.comp firstRaw)
    lobBinaryDepthPair_primrec).of_eq (fun _ => rfl)

def lobBinaryPayloadResult (kind firstRaw secondRaw : Nat) : Nat :=
  cantorPair 1 (cantorPair (lobBinaryOutputSort kind)
    (lobBinaryModePair kind firstRaw secondRaw)) + 1

theorem lobBinaryPayloadResult_code (kind firstRaw secondRaw : Nat) :
    lobBinaryPayloadResult kind firstRaw secondRaw =
      lobSubstitutionCode (lobBinaryOutputSort kind)
        (lobEdgeMode firstRaw) (lobEdgeDepth firstRaw) (lobEdgeTerm firstRaw)
        (lobBinaryConstructorCode kind
          (lobSubstitutionSource firstRaw) (lobSubstitutionSource secondRaw))
        (lobBinaryConstructorCode kind
          (lobSubstitutionTarget firstRaw) (lobSubstitutionTarget secondRaw)) + 1 :=
  rfl

theorem lobBinaryPayloadResult_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinaryPayloadResult input.1 input.2.1 input.2.2) := by
  have kind : Primrec (fun input : Nat × Nat × Nat => input.1) :=
    Primrec.fst
  have outputSort : Primrec (fun input : Nat × Nat × Nat =>
      lobBinaryOutputSort input.1) :=
    lobBinaryOutputSort_primrec.comp kind
  have body : Primrec (fun input : Nat × Nat × Nat =>
      cantorPair (lobBinaryOutputSort input.1)
        (lobBinaryModePair input.1 input.2.1 input.2.2)) :=
    cantorPair_primrec.comp outputSort lobBinaryModePair_primrec
  exact (Primrec.succ.comp (cantorPair_primrec.comp
    (Primrec.const 1) body)).of_eq (fun _ => rfl)

def lobBinaryContextResult (kind firstRaw secondRaw : Nat) : Nat :=
  if lobEdgeMode firstRaw = lobEdgeMode secondRaw then
    if lobEdgeDepth firstRaw = lobEdgeDepth secondRaw then
      if lobEdgeTerm firstRaw = lobEdgeTerm secondRaw then
        lobBinaryPayloadResult kind firstRaw secondRaw
      else 0
    else 0
  else 0

theorem lobBinaryContextResult_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinaryContextResult input.1 input.2.1 input.2.2) := by
  have firstRaw : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  have secondRaw : Primrec (fun input : Nat × Nat × Nat => input.2.2) :=
    Primrec.snd.comp Primrec.snd
  have mode : PrimrecPred (fun input : Nat × Nat × Nat =>
      lobEdgeMode input.2.1 = lobEdgeMode input.2.2) :=
    Primrec.eq.comp (lobEdgeMode_primrec.comp firstRaw)
      (lobEdgeMode_primrec.comp secondRaw)
  have depth : PrimrecPred (fun input : Nat × Nat × Nat =>
      lobEdgeDepth input.2.1 = lobEdgeDepth input.2.2) :=
    Primrec.eq.comp (lobEdgeDepth_primrec.comp firstRaw)
      (lobEdgeDepth_primrec.comp secondRaw)
  have term : PrimrecPred (fun input : Nat × Nat × Nat =>
      lobEdgeTerm input.2.1 = lobEdgeTerm input.2.2) :=
    Primrec.eq.comp (lobEdgeTerm_primrec.comp firstRaw)
      (lobEdgeTerm_primrec.comp secondRaw)
  exact (Primrec.ite mode
    (Primrec.ite depth
      (Primrec.ite term lobBinaryPayloadResult_primrec
        (Primrec.const 0)) (Primrec.const 0))
    (Primrec.const 0)).of_eq (fun _ => rfl)

def lobBinarySortResult (kind firstRaw secondRaw : Nat) : Nat :=
  if lobEdgeSort firstRaw = lobBinaryFirstSort kind then
    if lobEdgeSort secondRaw = lobBinarySecondSort kind then
      lobBinaryContextResult kind firstRaw secondRaw
    else 0
  else 0

theorem lobBinarySortResult_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinarySortResult input.1 input.2.1 input.2.2) := by
  have kind : Primrec (fun input : Nat × Nat × Nat => input.1) :=
    Primrec.fst
  have firstRaw : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  have secondRaw : Primrec (fun input : Nat × Nat × Nat => input.2.2) :=
    Primrec.snd.comp Primrec.snd
  have firstSort : PrimrecPred (fun input : Nat × Nat × Nat =>
      lobEdgeSort input.2.1 = lobBinaryFirstSort input.1) :=
    Primrec.eq.comp (lobEdgeSort_primrec.comp firstRaw)
      (lobBinaryFirstSort_primrec.comp kind)
  have secondSort : PrimrecPred (fun input : Nat × Nat × Nat =>
      lobEdgeSort input.2.2 = lobBinarySecondSort input.1) :=
    Primrec.eq.comp (lobEdgeSort_primrec.comp secondRaw)
      (lobBinarySecondSort_primrec.comp kind)
  exact (Primrec.ite firstSort
    (Primrec.ite secondSort lobBinaryContextResult_primrec
      (Primrec.const 0)) (Primrec.const 0)).of_eq (fun _ => rfl)

def lobBinarySubstitutionResult (kind first second : Nat) : Nat :=
  if kind = 0 then
    if first = second then lobSuccessorSubstitutionResult first else 0
  else if kind < 6 then
    let firstPayload := lobReadSubstitutionPayload first
    let secondPayload := lobReadSubstitutionPayload second
    if firstPayload = 0 then 0
    else if secondPayload = 0 then 0
    else
      let firstRaw := firstPayload - 1
      let secondRaw := secondPayload - 1
      lobBinarySortResult kind firstRaw secondRaw
  else 0

theorem lobBinarySubstitutionResult_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobBinarySubstitutionResult input.1 input.2.1 input.2.2) := by
  have kind : Primrec (fun input : Nat × Nat × Nat => input.1) :=
    Primrec.fst
  have first : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  have second : Primrec (fun input : Nat × Nat × Nat => input.2.2) :=
    Primrec.snd.comp Primrec.snd
  have firstPayload : Primrec (fun input : Nat × Nat × Nat =>
      lobReadSubstitutionPayload input.2.1) :=
    lobReadSubstitutionPayload_primrec.comp first
  have secondPayload : Primrec (fun input : Nat × Nat × Nat =>
      lobReadSubstitutionPayload input.2.2) :=
    lobReadSubstitutionPayload_primrec.comp second
  have firstRaw : Primrec (fun input : Nat × Nat × Nat =>
      lobReadSubstitutionPayload input.2.1 - 1) :=
    Primrec.nat_sub.comp firstPayload (Primrec.const 1)
  have secondRaw : Primrec (fun input : Nat × Nat × Nat =>
      lobReadSubstitutionPayload input.2.2 - 1) :=
    Primrec.nat_sub.comp secondPayload (Primrec.const 1)
  have body : Primrec (fun input : Nat × Nat × Nat =>
      lobBinarySortResult input.1
        (lobReadSubstitutionPayload input.2.1 - 1)
        (lobReadSubstitutionPayload input.2.2 - 1)) :=
    lobBinarySortResult_primrec.comp
      (Primrec.pair kind (Primrec.pair firstRaw secondRaw))
  have successor : Primrec (fun input : Nat × Nat × Nat =>
      lobSuccessorSubstitutionResult input.2.1) :=
    lobSuccessorSubstitutionResult_primrec.comp first
  have isSuccessor : PrimrecPred (fun input : Nat × Nat × Nat =>
      input.1 = 0) := Primrec.eq.comp kind (Primrec.const 0)
  have sameChildren : PrimrecPred (fun input : Nat × Nat × Nat =>
      input.2.1 = input.2.2) := Primrec.eq.comp first second
  have smallKind : PrimrecPred (fun input : Nat × Nat × Nat =>
      input.1 < 6) := Primrec.nat_lt.comp kind (Primrec.const 6)
  have firstEmpty : PrimrecPred (fun input : Nat × Nat × Nat =>
      lobReadSubstitutionPayload input.2.1 = 0) :=
    Primrec.eq.comp firstPayload (Primrec.const 0)
  have secondEmpty : PrimrecPred (fun input : Nat × Nat × Nat =>
      lobReadSubstitutionPayload input.2.2 = 0) :=
    Primrec.eq.comp secondPayload (Primrec.const 0)
  exact (Primrec.ite isSuccessor
    (Primrec.ite sameChildren successor (Primrec.const 0))
    (Primrec.ite smallKind
      (Primrec.ite firstEmpty (Primrec.const 0)
        (Primrec.ite secondEmpty (Primrec.const 0) body))
      (Primrec.const 0))).of_eq (fun _ => rfl)

theorem lobBinarySubstitutionResult_successor (first second : Nat) :
    lobBinarySubstitutionResult 0 first second =
      if first = second then lobSuccessorSubstitutionResult first else 0 := rfl

theorem lobBinarySubstitutionCorrect
    (kind mode depth termCode firstSource firstTarget secondSource secondTarget : Nat)
    (validKind : 1 ≤ kind ∧ kind ≤ 5)
    (firstCorrect : lobSubstitutionCorrect (lobBinaryFirstSort kind)
      mode depth termCode firstSource firstTarget)
    (secondCorrect : lobSubstitutionCorrect (lobBinarySecondSort kind)
      mode depth termCode secondSource secondTarget) :
    lobSubstitutionCorrect (lobBinaryOutputSort kind) mode depth termCode
      (lobBinaryConstructorCode kind firstSource secondSource)
      (lobBinaryConstructorCode kind firstTarget secondTarget) := by
  have originalFirst := firstCorrect
  obtain ⟨validMode, term, termCodeEq, _⟩ := firstCorrect
  have first : lobSubstitutionCorrect (lobBinaryFirstSort kind)
      mode depth term.cantorCode firstSource firstTarget := by
    rw [← termCodeEq]
    exact originalFirst
  have second : lobSubstitutionCorrect (lobBinarySecondSort kind)
      mode depth term.cantorCode secondSource secondTarget := by
    rw [← termCodeEq]
    exact secondCorrect
  have cases : kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨leftSource, leftTarget, leftCode, leftResult, leftSub⟩ :=
      lobSubstitutionCorrect_term_parts mode depth term _ _
        (by simpa [lobBinaryFirstSort] using first)
    obtain ⟨rightSource, rightTarget, rightCode, rightResult, rightSub⟩ :=
      lobSubstitutionCorrect_term_parts mode depth term _ _
        (by simpa [lobBinarySecondSort] using second)
    have sourceCode : lobBinaryConstructorCode 1 firstSource secondSource =
        (Term.add leftSource rightSource).cantorCode := by
      rw [leftCode, rightCode]
      exact lobBinaryConstructorCode_add _ _
    have targetCode : lobBinaryConstructorCode 1 firstTarget secondTarget =
        (Term.add leftTarget rightTarget).cantorCode := by
      rw [leftResult, rightResult]
      exact lobBinaryConstructorCode_add _ _
    have base := lobSubstitutionCorrect_term mode depth validMode term
      (.add leftSource rightSource)
    simpa [lobBinaryOutputSort, Term.substitute,
      ← leftSub, ← rightSub, ← sourceCode, ← targetCode,
      ← termCodeEq] using base
  · obtain ⟨leftSource, leftTarget, leftCode, leftResult, leftSub⟩ :=
      lobSubstitutionCorrect_term_parts mode depth term _ _
        (by simpa [lobBinaryFirstSort] using first)
    obtain ⟨rightSource, rightTarget, rightCode, rightResult, rightSub⟩ :=
      lobSubstitutionCorrect_term_parts mode depth term _ _
        (by simpa [lobBinarySecondSort] using second)
    have sourceCode : lobBinaryConstructorCode 2 firstSource secondSource =
        (Term.multiply leftSource rightSource).cantorCode := by
      rw [leftCode, rightCode]
      exact lobBinaryConstructorCode_multiply _ _
    have targetCode : lobBinaryConstructorCode 2 firstTarget secondTarget =
        (Term.multiply leftTarget rightTarget).cantorCode := by
      rw [leftResult, rightResult]
      exact lobBinaryConstructorCode_multiply _ _
    have base := lobSubstitutionCorrect_term mode depth validMode term
      (.multiply leftSource rightSource)
    simpa [lobBinaryOutputSort, Term.substitute,
      ← leftSub, ← rightSub, ← sourceCode, ← targetCode,
      ← termCodeEq] using base
  · obtain ⟨leftSource, leftTarget, leftCode, leftResult, leftSub⟩ :=
      lobSubstitutionCorrect_term_parts mode depth term _ _
        (by simpa [lobBinaryFirstSort] using first)
    obtain ⟨rightSource, rightTarget, rightCode, rightResult, rightSub⟩ :=
      lobSubstitutionCorrect_arguments_parts mode depth term _ _
        (by simpa [lobBinarySecondSort] using second)
    have sourceCode : lobBinaryConstructorCode 3 firstSource secondSource =
        cantorEncode (TermArgs.cons leftSource rightSource) := by
      rw [leftCode, rightCode]
      exact lobBinaryConstructorCode_cons _ _
    have targetCode : lobBinaryConstructorCode 3 firstTarget secondTarget =
        cantorEncode (TermArgs.cons leftTarget rightTarget) := by
      rw [leftResult, rightResult]
      exact lobBinaryConstructorCode_cons _ _
    have base := lobSubstitutionCorrect_arguments mode depth validMode term
      (.cons leftSource rightSource)
    simpa [lobBinaryOutputSort, TermArgs.substitute,
      ← leftSub, ← rightSub, ← sourceCode, ← targetCode,
      ← termCodeEq] using base
  · obtain ⟨leftSource, leftTarget, leftCode, leftResult, leftSub⟩ :=
      lobSubstitutionCorrect_term_parts mode depth term _ _
        (by simpa [lobBinaryFirstSort] using first)
    obtain ⟨rightSource, rightTarget, rightCode, rightResult, rightSub⟩ :=
      lobSubstitutionCorrect_term_parts mode depth term _ _
        (by simpa [lobBinarySecondSort] using second)
    have sourceCode : lobBinaryConstructorCode 4 firstSource secondSource =
        (Formula.equal leftSource rightSource).cantorCode := by
      rw [leftCode, rightCode]
      exact lobBinaryConstructorCode_equal _ _
    have targetCode : lobBinaryConstructorCode 4 firstTarget secondTarget =
        (Formula.equal leftTarget rightTarget).cantorCode := by
      rw [leftResult, rightResult]
      exact lobBinaryConstructorCode_equal _ _
    have base := lobSubstitutionCorrect_formula mode depth validMode term
      (.equal leftSource rightSource)
    simpa [lobBinaryOutputSort, Formula.substitute,
      ← leftSub, ← rightSub, ← sourceCode, ← targetCode,
      ← termCodeEq] using base
  · obtain ⟨leftSource, leftTarget, leftCode, leftResult, leftSub⟩ :=
      lobSubstitutionCorrect_formula_parts mode depth term _ _
        (by simpa [lobBinaryFirstSort] using first)
    obtain ⟨rightSource, rightTarget, rightCode, rightResult, rightSub⟩ :=
      lobSubstitutionCorrect_formula_parts mode depth term _ _
        (by simpa [lobBinarySecondSort] using second)
    have sourceCode : lobBinaryConstructorCode 5 firstSource secondSource =
        (Formula.implies leftSource rightSource).cantorCode := by
      rw [leftCode, rightCode]
      exact lobBinaryConstructorCode_implies _ _
    have targetCode : lobBinaryConstructorCode 5 firstTarget secondTarget =
        (Formula.implies leftTarget rightTarget).cantorCode := by
      rw [leftResult, rightResult]
      exact lobBinaryConstructorCode_implies _ _
    have base := lobSubstitutionCorrect_formula mode depth validMode term
      (.implies leftSource rightSource)
    simpa [lobBinaryOutputSort, Formula.substitute,
      ← leftSub, ← rightSub, ← sourceCode, ← targetCode,
      ← termCodeEq] using base

theorem lobBinarySortResult_guards (kind firstRaw secondRaw : Nat)
    (accepted : lobBinarySortResult kind firstRaw secondRaw ≠ 0) :
    lobEdgeSort firstRaw = lobBinaryFirstSort kind ∧
      lobEdgeSort secondRaw = lobBinarySecondSort kind ∧
      lobEdgeMode firstRaw = lobEdgeMode secondRaw ∧
      lobEdgeDepth firstRaw = lobEdgeDepth secondRaw ∧
      lobEdgeTerm firstRaw = lobEdgeTerm secondRaw := by
  unfold lobBinarySortResult lobBinaryContextResult at accepted
  split_ifs at accepted with firstSort secondSort mode depth term
  · exact ⟨firstSort, secondSort, mode, depth, term⟩
  all_goals simp at accepted

theorem lobBinarySubstitutionResult_complete
    (kind mode depth : Nat) (term : Term)
    (firstSource firstTarget secondSource secondTarget : Nat)
    (validKind : 1 ≤ kind ∧ kind ≤ 5) :
    lobBinarySubstitutionResult kind
        (lobSubstitutionCode (lobBinaryFirstSort kind) mode depth
          term.cantorCode firstSource firstTarget + 1)
        (lobSubstitutionCode (lobBinarySecondSort kind) mode depth
          term.cantorCode secondSource secondTarget + 1) =
      lobSubstitutionCode (lobBinaryOutputSort kind) mode depth
        term.cantorCode
        (lobBinaryConstructorCode kind firstSource secondSource)
        (lobBinaryConstructorCode kind firstTarget secondTarget) + 1 := by
  have notZero : kind ≠ 0 := by omega
  have small : kind < 6 := by omega
  simp [lobBinarySubstitutionResult, notZero, small,
    lobReadSubstitutionPayload_substitution, lobBinarySortResult,
    lobBinaryContextResult, lobBinaryPayloadResult_code,
    lobEdgeSort, lobEdgeMode, lobEdgeDepth, lobEdgeTerm,
    lobSubstitutionSource_code, lobSubstitutionTarget_code,
    cantorLeft_pair, cantorRight_pair]

theorem lobSuccessorSubstitutionResult_sound (first : Nat)
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound (lobSuccessorSubstitutionResult first) := by
  by_cases rejected : lobSuccessorSubstitutionResult first = 0
  · exact Or.inl rejected
  have nonempty : lobReadSubstitutionPayload first ≠ 0 := by
    intro empty
    exact rejected (by simp [lobSuccessorSubstitutionResult, empty])
  obtain ⟨sort, mode, depth, termCode, sourceCode, targetCode,
      firstCode, correct⟩ :=
    lobReadSubstitutionPayload_of_sound first firstSound nonempty
  have termSort : sort = 1 := by
    by_contra wrong
    exact rejected (by simp [lobSuccessorSubstitutionResult, firstCode,
      lobReadSubstitutionPayload_substitution, wrong, cantorLeft_pair])
  subst sort
  have originalCorrect := correct
  obtain ⟨validMode, term, termCodeEq, _⟩ := correct
  have decoded : lobSubstitutionCorrect 1 mode depth term.cantorCode
      sourceCode targetCode := by
    rw [← termCodeEq]
    exact originalCorrect
  obtain ⟨source, target, sourceEq, targetEq, substitution⟩ :=
    lobSubstitutionCorrect_term_parts mode depth term _ _ decoded
  have result : lobSuccessorSubstitutionResult first =
      lobSubstitutionCode 1 mode depth term.cantorCode
        (Term.successor source).cantorCode
        (Term.successor target).cantorCode + 1 := by
    rw [firstCode, termCodeEq, sourceEq, targetEq]
    exact lobSuccessorSubstitutionResult_complete mode depth term source target
  have nextCorrect : lobSubstitutionCorrect 1 mode depth term.cantorCode
      (Term.successor source).cantorCode
      (Term.successor target).cantorCode := by
    simpa only [Term.substitute, ← substitution] using
      (lobSubstitutionCorrect_term mode depth validMode term
        (.successor source))
  exact Or.inr (Or.inr (Or.inl ⟨1, mode, depth, term.cantorCode,
    (Term.successor source).cantorCode,
    (Term.successor target).cantorCode, result, nextCorrect⟩))

theorem lobBinarySubstitutionResult_sound (kind first second : Nat)
    (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second) :
    lobAuxJudgmentSound (lobBinarySubstitutionResult kind first second) := by
  by_cases isZero : kind = 0
  · subst kind
    by_cases same : first = second
    · simpa [lobBinarySubstitutionResult_successor, same] using
        lobSuccessorSubstitutionResult_sound first firstSound
    · exact Or.inl (by simp [lobBinarySubstitutionResult_successor, same])
  by_cases rejected : lobBinarySubstitutionResult kind first second = 0
  · exact Or.inl rejected
  have accepted : lobBinarySubstitutionResult kind first second ≠ 0 := rejected
  have small : kind < 6 := by
    by_contra large
    exact accepted (by simp [lobBinarySubstitutionResult, isZero,
      show ¬ kind < 6 by omega])
  have firstNonzero : lobReadSubstitutionPayload first ≠ 0 := by
    intro empty
    exact accepted (by simp [lobBinarySubstitutionResult, isZero, small,
      empty])
  have secondNonzero : lobReadSubstitutionPayload second ≠ 0 := by
    intro empty
    exact accepted (by simp [lobBinarySubstitutionResult, isZero, small,
      empty])
  obtain ⟨firstSort, mode, depth, termCode, firstSource, firstTarget,
      firstCode, firstCorrect⟩ :=
    lobReadSubstitutionPayload_of_sound first firstSound firstNonzero
  obtain ⟨secondSort, secondMode, secondDepth, secondTerm,
      secondSource, secondTarget, secondCode, secondCorrect⟩ :=
    lobReadSubstitutionPayload_of_sound second secondSound secondNonzero
  let firstRaw := cantorPair firstSort (cantorPair mode
    (cantorPair depth (cantorPair termCode (cantorPair firstSource firstTarget))))
  let secondRaw := cantorPair secondSort (cantorPair secondMode
    (cantorPair secondDepth
      (cantorPair secondTerm (cantorPair secondSource secondTarget))))
  have firstPayload : lobReadSubstitutionPayload first = firstRaw + 1 := by
    rw [firstCode, lobReadSubstitutionPayload_substitution]
  have secondPayload : lobReadSubstitutionPayload second = secondRaw + 1 := by
    rw [secondCode, lobReadSubstitutionPayload_substitution]
  have normalized : lobBinarySubstitutionResult kind first second =
      lobBinarySortResult kind firstRaw secondRaw := by
    simp only [lobBinarySubstitutionResult, isZero, small, ↓reduceIte,
      firstPayload, secondPayload, Nat.add_one_ne_zero,
      Nat.add_sub_cancel_right]
  have guardAccepted : lobBinarySortResult kind firstRaw secondRaw ≠ 0 := by
    rw [← normalized]
    exact accepted
  obtain ⟨firstSortEq, secondSortEq, modeEq, depthEq, termEq⟩ :=
    lobBinarySortResult_guards kind firstRaw secondRaw guardAccepted
  have sortFirst : firstSort = lobBinaryFirstSort kind := by
    simpa [firstRaw, lobEdgeSort, cantorLeft_pair] using firstSortEq
  have sortSecond : secondSort = lobBinarySecondSort kind := by
    simpa [secondRaw, lobEdgeSort, cantorLeft_pair] using secondSortEq
  have modeMatch : mode = secondMode := by
    simpa [firstRaw, secondRaw, lobEdgeMode, cantorLeft_pair,
      cantorRight_pair] using modeEq
  have depthMatch : depth = secondDepth := by
    simpa [firstRaw, secondRaw, lobEdgeDepth, cantorLeft_pair,
      cantorRight_pair] using depthEq
  have termMatch : termCode = secondTerm := by
    simpa [firstRaw, secondRaw, lobEdgeTerm, cantorLeft_pair,
      cantorRight_pair] using termEq
  have validKind : 1 ≤ kind ∧ kind ≤ 5 := by omega
  have firstValid : lobSubstitutionCorrect (lobBinaryFirstSort kind) mode
      depth termCode firstSource firstTarget := by
    rw [← sortFirst]
    exact firstCorrect
  have secondValid : lobSubstitutionCorrect (lobBinarySecondSort kind) mode
      depth termCode secondSource secondTarget := by
    rw [← sortSecond, modeMatch, depthMatch, termMatch]
    exact secondCorrect
  have outputValid := lobBinarySubstitutionCorrect kind mode depth termCode
    firstSource firstTarget secondSource secondTarget validKind
    firstValid secondValid
  obtain ⟨_, term, termCodeEq, _⟩ := firstValid
  have normalizedFirst : first = lobSubstitutionCode
      (lobBinaryFirstSort kind) mode depth term.cantorCode
      firstSource firstTarget + 1 := by
    rw [firstCode, sortFirst, termCodeEq]
  have normalizedSecond : second = lobSubstitutionCode
      (lobBinarySecondSort kind) mode depth term.cantorCode
      secondSource secondTarget + 1 := by
    rw [secondCode, sortSecond, ← modeMatch, ← depthMatch,
      ← termMatch, termCodeEq]
  have result : lobBinarySubstitutionResult kind first second =
      lobSubstitutionCode (lobBinaryOutputSort kind) mode depth
        term.cantorCode
        (lobBinaryConstructorCode kind firstSource secondSource)
        (lobBinaryConstructorCode kind firstTarget secondTarget) + 1 := by
    rw [normalizedFirst, normalizedSecond]
    exact lobBinarySubstitutionResult_complete kind mode depth term
      firstSource firstTarget secondSource secondTarget validKind
  have correct : lobSubstitutionCorrect (lobBinaryOutputSort kind)
      mode depth term.cantorCode
      (lobBinaryConstructorCode kind firstSource secondSource)
      (lobBinaryConstructorCode kind firstTarget secondTarget) := by
    rw [← termCodeEq]
    exact outputValid
  exact Or.inr (Or.inr (Or.inl ⟨lobBinaryOutputSort kind, mode, depth,
    term.cantorCode,
    lobBinaryConstructorCode kind firstSource secondSource,
    lobBinaryConstructorCode kind firstTarget secondTarget, result, correct⟩))

def lobBinaryTagKind (tag : Nat) : Nat :=
  if tag = 9 then 0
  else if tag = 10 then 1
  else if tag = 11 then 2
  else if tag = 14 then 3
  else if tag = 16 then 4
  else if tag = 17 then 5
  else 6

theorem lobBinaryTagKind_primrec : Primrec lobBinaryTagKind := by
  have nine : PrimrecPred (fun tag : Nat => tag = 9) :=
    Primrec.eq.comp Primrec.id (Primrec.const 9)
  have ten : PrimrecPred (fun tag : Nat => tag = 10) :=
    Primrec.eq.comp Primrec.id (Primrec.const 10)
  have eleven : PrimrecPred (fun tag : Nat => tag = 11) :=
    Primrec.eq.comp Primrec.id (Primrec.const 11)
  have fourteen : PrimrecPred (fun tag : Nat => tag = 14) :=
    Primrec.eq.comp Primrec.id (Primrec.const 14)
  have sixteen : PrimrecPred (fun tag : Nat => tag = 16) :=
    Primrec.eq.comp Primrec.id (Primrec.const 16)
  have seventeen : PrimrecPred (fun tag : Nat => tag = 17) :=
    Primrec.eq.comp Primrec.id (Primrec.const 17)
  exact (Primrec.ite nine (Primrec.const 0)
    (Primrec.ite ten (Primrec.const 1)
      (Primrec.ite eleven (Primrec.const 2)
        (Primrec.ite fourteen (Primrec.const 3)
          (Primrec.ite sixteen (Primrec.const 4)
            (Primrec.ite seventeen (Primrec.const 5)
              (Primrec.const 6))))))).of_eq (fun _ => rfl)

def lobCallSubstitutionResult (first second : Nat) : Nat :=
  let payload := lobReadSubstitutionPayload first
  let function := lobReadDataPayload second
  if payload = 0 then 0
  else if function = 0 then 0
  else if lobEdgeSort (payload - 1) = 2 then
    if cantorPRCodeValid (function - 1) then
      lobSubstitutionCode 1
        (lobEdgeMode (payload - 1))
        (lobEdgeDepth (payload - 1))
        (lobEdgeTerm (payload - 1))
        (cantorTermCallCode (function - 1)
          (lobSubstitutionSource (payload - 1)))
        (cantorTermCallCode (function - 1)
          (lobSubstitutionTarget (payload - 1))) + 1
    else 0
  else 0

theorem lobCallSubstitutionResult_primrec :
    Primrec₂ lobCallSubstitutionResult := by
  have first : Primrec (fun input : Nat × Nat => input.1) := Primrec.fst
  have second : Primrec (fun input : Nat × Nat => input.2) := Primrec.snd
  have payload : Primrec (fun input : Nat × Nat =>
      lobReadSubstitutionPayload input.1) :=
    lobReadSubstitutionPayload_primrec.comp first
  have function : Primrec (fun input : Nat × Nat =>
      lobReadDataPayload input.2) :=
    lobReadDataPayload_primrec.comp second
  have raw : Primrec (fun input : Nat × Nat =>
      lobReadSubstitutionPayload input.1 - 1) :=
    Primrec.nat_sub.comp payload (Primrec.const 1)
  have functionCode : Primrec (fun input : Nat × Nat =>
      lobReadDataPayload input.2 - 1) :=
    Primrec.nat_sub.comp function (Primrec.const 1)
  have mode : Primrec (fun input : Nat × Nat =>
      lobEdgeMode (lobReadSubstitutionPayload input.1 - 1)) :=
    lobEdgeMode_primrec.comp raw
  have depth : Primrec (fun input : Nat × Nat =>
      lobEdgeDepth (lobReadSubstitutionPayload input.1 - 1)) :=
    lobEdgeDepth_primrec.comp raw
  have term : Primrec (fun input : Nat × Nat =>
      lobEdgeTerm (lobReadSubstitutionPayload input.1 - 1)) :=
    lobEdgeTerm_primrec.comp raw
  have source : Primrec (fun input : Nat × Nat =>
      cantorTermCallCode (lobReadDataPayload input.2 - 1)
        (lobSubstitutionSource (lobReadSubstitutionPayload input.1 - 1))) :=
    cantorTermCallCode_primrec.comp functionCode
      (lobSubstitutionSource_primrec.comp raw)
  have target : Primrec (fun input : Nat × Nat =>
      cantorTermCallCode (lobReadDataPayload input.2 - 1)
        (lobSubstitutionTarget (lobReadSubstitutionPayload input.1 - 1))) :=
    cantorTermCallCode_primrec.comp functionCode
      (lobSubstitutionTarget_primrec.comp raw)
  have result : Primrec (fun input : Nat × Nat =>
      lobSubstitutionCode 1
        (lobEdgeMode (lobReadSubstitutionPayload input.1 - 1))
        (lobEdgeDepth (lobReadSubstitutionPayload input.1 - 1))
        (lobEdgeTerm (lobReadSubstitutionPayload input.1 - 1))
        (cantorTermCallCode (lobReadDataPayload input.2 - 1)
          (lobSubstitutionSource (lobReadSubstitutionPayload input.1 - 1)))
        (cantorTermCallCode (lobReadDataPayload input.2 - 1)
          (lobSubstitutionTarget (lobReadSubstitutionPayload input.1 - 1))) + 1) :=
    Primrec.succ.comp (lobSubstitutionCode_primrec.comp
      (Primrec.pair (Primrec.const 1)
        (Primrec.pair mode (Primrec.pair depth
          (Primrec.pair term (Primrec.pair source target))))))
  have emptyPayload : PrimrecPred (fun input : Nat × Nat =>
      lobReadSubstitutionPayload input.1 = 0) :=
    Primrec.eq.comp payload (Primrec.const 0)
  have emptyFunction : PrimrecPred (fun input : Nat × Nat =>
      lobReadDataPayload input.2 = 0) :=
    Primrec.eq.comp function (Primrec.const 0)
  have argumentSort : PrimrecPred (fun input : Nat × Nat =>
      lobEdgeSort (lobReadSubstitutionPayload input.1 - 1) = 2) :=
    Primrec.eq.comp (lobEdgeSort_primrec.comp raw) (Primrec.const 2)
  have validFunction : PrimrecPred (fun input : Nat × Nat =>
      cantorPRCodeValid (lobReadDataPayload input.2 - 1) = true) :=
    Primrec.eq.comp (cantorPRCodeValid_primrec.comp functionCode)
      (Primrec.const true)
  exact ((Primrec.ite emptyPayload (Primrec.const 0)
    (Primrec.ite emptyFunction (Primrec.const 0)
      (Primrec.ite argumentSort
        (Primrec.ite validFunction result (Primrec.const 0))
        (Primrec.const 0)))).to₂).of_eq (fun _ _ => rfl)

theorem lobCallSubstitutionResult_complete (mode depth : Nat)
    (term : Term) (function : PRCode) (source target : TermArgs) :
    lobCallSubstitutionResult
        (lobSubstitutionCode 2 mode depth term.cantorCode
          (cantorEncode source) (cantorEncode target) + 1)
        (lobDataCode (cantorEncode function) + 1) =
      lobSubstitutionCode 1 mode depth term.cantorCode
        (Term.call function source).cantorCode
        (Term.call function target).cantorCode + 1 := by
  have valid : cantorPRCodeValid (cantorEncode function) = true := by
    rw [cantorPRCodeValid_correct]
    change (PRCode.ofTree (cantorTreeOf
      (cantorTreeCode function.toTree))).isSome = true
    simp [cantorTreeOf_code, PRCode.ofTree_toTree]
  simp [lobCallSubstitutionResult, lobReadSubstitutionPayload_substitution,
    lobReadDataPayload_data, lobEdgeSort, lobEdgeMode, lobEdgeDepth,
    lobEdgeTerm, lobSubstitutionSource_code, lobSubstitutionTarget_code,
    valid, cantorTermCallCode_correct, cantorLeft_pair, cantorRight_pair]

theorem lobCallSubstitutionResult_sound (first second : Nat)
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound (lobCallSubstitutionResult first second) := by
  by_cases rejected : lobCallSubstitutionResult first second = 0
  · exact Or.inl rejected
  have firstNonzero : lobReadSubstitutionPayload first ≠ 0 := by
    intro empty
    exact rejected (by simp [lobCallSubstitutionResult, empty])
  have secondNonzero : lobReadDataPayload second ≠ 0 := by
    intro empty
    exact rejected (by simp [lobCallSubstitutionResult, empty])
  have argumentSort : lobEdgeSort (lobReadSubstitutionPayload first - 1) = 2 := by
    by_contra wrong
    exact rejected (by simp [lobCallSubstitutionResult, wrong])
  let raw := lobReadDataPayload second - 1
  cases decoded : PRCode.ofTree (cantorTreeOf raw) with
  | none =>
      have invalid : cantorPRCodeValid raw = false := by
        simp [cantorPRCodeValid_correct, decoded]
      exact (rejected (by simp [lobCallSubstitutionResult, raw, invalid])).elim
  | some function =>
      have tree : cantorTreeOf raw = function.toTree :=
        (PRCode.toTree_of_ofTree function _ decoded).symm
      have code : raw = cantorEncode function := by
        change raw = cantorTreeCode function.toTree
        rw [← tree, cantorTreeCode_of]
      obtain ⟨sort, mode, depth, termCode, sourceCode, targetCode,
          firstCode, correct⟩ :=
        lobReadSubstitutionPayload_of_sound first firstSound firstNonzero
      have sortEq : sort = 2 := by
        simpa [firstCode, lobReadSubstitutionPayload_substitution,
          lobEdgeSort, cantorLeft_pair] using argumentSort
      subst sort
      have originalCorrect := correct
      obtain ⟨validMode, term, termCodeEq, _⟩ := correct
      have argumentsCorrect : lobSubstitutionCorrect 2 mode depth term.cantorCode
          sourceCode targetCode := by
        rw [← termCodeEq]
        exact originalCorrect
      obtain ⟨source, target, sourceEq, targetEq, substitution⟩ :=
        lobSubstitutionCorrect_arguments_parts mode depth term _ _ argumentsCorrect
      have matchingFirst : first =
          lobSubstitutionCode 2 mode depth term.cantorCode
            (cantorEncode source) (cantorEncode target) + 1 := by
        rw [firstCode, termCodeEq, sourceEq, targetEq]
      have matchingSecond : lobReadDataPayload second =
          cantorEncode function + 1 := by
        cases payload : lobReadDataPayload second with
        | zero => exact (secondNonzero payload).elim
        | succ value =>
            have rawCode : value = cantorEncode function := by
              simpa [raw, payload] using code
            simp [payload, rawCode]
      have sameSecond : lobCallSubstitutionResult first second =
          lobCallSubstitutionResult first
            (lobDataCode (cantorEncode function) + 1) := by
        simp only [lobCallSubstitutionResult, matchingSecond,
          lobReadDataPayload_data]
      have result : lobCallSubstitutionResult first second =
          lobSubstitutionCode 1 mode depth term.cantorCode
            (Term.call function source).cantorCode
            (Term.call function target).cantorCode + 1 := by
        rw [sameSecond, matchingFirst]
        exact lobCallSubstitutionResult_complete mode depth term function source target
      have nextCorrect : lobSubstitutionCorrect 1 mode depth term.cantorCode
          (Term.call function source).cantorCode
          (Term.call function target).cantorCode := by
        simpa only [Term.substitute, ← substitution] using
          (lobSubstitutionCorrect_term mode depth validMode term
            (.call function source))
      exact Or.inr (Or.inr (Or.inl ⟨1, mode, depth, term.cantorCode,
        (Term.call function source).cantorCode,
        (Term.call function target).cantorCode, result, nextCorrect⟩))

def lobQuantifierSubstitutionOutput (firstRaw secondRaw : Nat) : Nat :=
  lobSubstitutionCode 0
    (lobEdgeMode firstRaw)
    (lobEdgeDepth firstRaw - 1)
    (cantorLeft (cantorRight secondRaw))
    (cantorUniversalFormulaCode (lobSubstitutionSource firstRaw))
    (cantorUniversalFormulaCode (lobSubstitutionTarget firstRaw)) + 1

theorem lobQuantifierSubstitutionOutput_primrec :
    Primrec₂ lobQuantifierSubstitutionOutput := by
  have first : Primrec (fun input : Nat × Nat => input.1) := Primrec.fst
  have second : Primrec (fun input : Nat × Nat => input.2) := Primrec.snd
  have mode : Primrec (fun input : Nat × Nat =>
      lobEdgeMode input.1) := lobEdgeMode_primrec.comp first
  have depth : Primrec (fun input : Nat × Nat =>
      lobEdgeDepth input.1 - 1) :=
    Primrec.nat_sub.comp (lobEdgeDepth_primrec.comp first) (Primrec.const 1)
  have term : Primrec (fun input : Nat × Nat =>
      cantorLeft (cantorRight input.2)) :=
    cantorLeft_primrec.comp (cantorRight_primrec.comp second)
  have source : Primrec (fun input : Nat × Nat =>
      cantorUniversalFormulaCode (lobSubstitutionSource input.1)) :=
    cantorUniversalFormulaCode_primrec.comp
      (lobSubstitutionSource_primrec.comp first)
  have target : Primrec (fun input : Nat × Nat =>
      cantorUniversalFormulaCode (lobSubstitutionTarget input.1)) :=
    cantorUniversalFormulaCode_primrec.comp
      (lobSubstitutionTarget_primrec.comp first)
  exact ((Primrec.succ.comp (lobSubstitutionCode_primrec.comp
    (Primrec.pair (Primrec.const 0)
      (Primrec.pair mode (Primrec.pair depth
        (Primrec.pair term (Primrec.pair source target))))))).to₂).of_eq
          (fun _ _ => rfl)

def lobQuantifierSubstitutionResult (first second : Nat) : Nat :=
  let firstPayload := lobReadSubstitutionPayload first
  let secondPayload := lobReadShiftPayload second
  if firstPayload = 0 then 0
  else if secondPayload = 0 then 0
  else
    let firstRaw := firstPayload - 1
    let secondRaw := secondPayload - 1
    if lobEdgeSort firstRaw = 0 then
      if lobEdgeDepth firstRaw = 0 then 0
      else if cantorLeft secondRaw = 0 then
        if lobEdgeTerm firstRaw = cantorRight (cantorRight secondRaw) then
          lobQuantifierSubstitutionOutput firstRaw secondRaw
        else 0
      else 0
    else 0

theorem lobQuantifierSubstitutionResult_primrec :
    Primrec₂ lobQuantifierSubstitutionResult := by
  have first : Primrec (fun input : Nat × Nat => input.1) := Primrec.fst
  have second : Primrec (fun input : Nat × Nat => input.2) := Primrec.snd
  have firstPayload : Primrec (fun input : Nat × Nat =>
      lobReadSubstitutionPayload input.1) :=
    lobReadSubstitutionPayload_primrec.comp first
  have secondPayload : Primrec (fun input : Nat × Nat =>
      lobReadShiftPayload input.2) :=
    lobReadShiftPayload_primrec.comp second
  have firstRaw : Primrec (fun input : Nat × Nat =>
      lobReadSubstitutionPayload input.1 - 1) :=
    Primrec.nat_sub.comp firstPayload (Primrec.const 1)
  have secondRaw : Primrec (fun input : Nat × Nat =>
      lobReadShiftPayload input.2 - 1) :=
    Primrec.nat_sub.comp secondPayload (Primrec.const 1)
  have output : Primrec (fun input : Nat × Nat =>
      lobQuantifierSubstitutionOutput
        (lobReadSubstitutionPayload input.1 - 1)
        (lobReadShiftPayload input.2 - 1)) :=
    lobQuantifierSubstitutionOutput_primrec.comp firstRaw secondRaw
  have emptyFirst : PrimrecPred (fun input : Nat × Nat =>
      lobReadSubstitutionPayload input.1 = 0) :=
    Primrec.eq.comp firstPayload (Primrec.const 0)
  have emptySecond : PrimrecPred (fun input : Nat × Nat =>
      lobReadShiftPayload input.2 = 0) :=
    Primrec.eq.comp secondPayload (Primrec.const 0)
  have formulaSort : PrimrecPred (fun input : Nat × Nat =>
      lobEdgeSort (lobReadSubstitutionPayload input.1 - 1) = 0) :=
    Primrec.eq.comp (lobEdgeSort_primrec.comp firstRaw) (Primrec.const 0)
  have emptyDepth : PrimrecPred (fun input : Nat × Nat =>
      lobEdgeDepth (lobReadSubstitutionPayload input.1 - 1) = 0) :=
    Primrec.eq.comp (lobEdgeDepth_primrec.comp firstRaw) (Primrec.const 0)
  have zeroCutoff : PrimrecPred (fun input : Nat × Nat =>
      cantorLeft (lobReadShiftPayload input.2 - 1) = 0) :=
    Primrec.eq.comp (cantorLeft_primrec.comp secondRaw) (Primrec.const 0)
  have shiftedTerm : Primrec (fun input : Nat × Nat =>
      cantorRight (cantorRight (lobReadShiftPayload input.2 - 1))) :=
    cantorRight_primrec.comp (cantorRight_primrec.comp secondRaw)
  have matchingTerm : PrimrecPred (fun input : Nat × Nat =>
      lobEdgeTerm (lobReadSubstitutionPayload input.1 - 1) =
        cantorRight (cantorRight (lobReadShiftPayload input.2 - 1))) :=
    Primrec.eq.comp (lobEdgeTerm_primrec.comp firstRaw) shiftedTerm
  exact ((Primrec.ite emptyFirst (Primrec.const 0)
    (Primrec.ite emptySecond (Primrec.const 0)
      (Primrec.ite formulaSort
        (Primrec.ite emptyDepth (Primrec.const 0)
          (Primrec.ite zeroCutoff
            (Primrec.ite matchingTerm output (Primrec.const 0))
            (Primrec.const 0)))
        (Primrec.const 0)))).to₂).of_eq (fun _ _ => rfl)

theorem lobQuantifierSubstitutionResult_complete (mode depth : Nat)
    (term : Term) (source target : Formula) :
    lobQuantifierSubstitutionResult
        (lobSubstitutionCode 0 mode (depth + 1) term.shift.cantorCode
          source.cantorCode target.cantorCode + 1)
        (lobShiftCode 0 term.cantorCode term.shift.cantorCode + 1) =
      lobSubstitutionCode 0 mode depth term.cantorCode
        (Formula.universal source).cantorCode
        (Formula.universal target).cantorCode + 1 := by
  simp [lobQuantifierSubstitutionResult, lobQuantifierSubstitutionOutput,
    lobReadSubstitutionPayload_substitution, lobReadShiftPayload_shift,
    lobEdgeSort, lobEdgeDepth, lobEdgeMode, lobEdgeTerm,
    lobSubstitutionSource_code, lobSubstitutionTarget_code,
    cantorUniversalFormulaCode_correct, cantorLeft_pair, cantorRight_pair]

theorem lobQuantifierSubstitutionResult_sound (first second : Nat)
    (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second) :
    lobAuxJudgmentSound (lobQuantifierSubstitutionResult first second) := by
  by_cases rejected : lobQuantifierSubstitutionResult first second = 0
  · exact Or.inl rejected
  have firstNonzero : lobReadSubstitutionPayload first ≠ 0 := by
    intro empty
    exact rejected (by simp [lobQuantifierSubstitutionResult, empty])
  have secondNonzero : lobReadShiftPayload second ≠ 0 := by
    intro empty
    exact rejected (by simp [lobQuantifierSubstitutionResult, empty])
  have formulaSort : lobEdgeSort (lobReadSubstitutionPayload first - 1) = 0 := by
    by_contra wrong
    exact rejected (by simp [lobQuantifierSubstitutionResult, wrong])
  have nonzeroDepth : lobEdgeDepth (lobReadSubstitutionPayload first - 1) ≠ 0 := by
    intro wrong
    exact rejected (by simp [lobQuantifierSubstitutionResult, wrong])
  have zeroCutoff : cantorLeft (lobReadShiftPayload second - 1) = 0 := by
    by_contra wrong
    exact rejected (by simp [lobQuantifierSubstitutionResult, wrong])
  have matchingTerm : lobEdgeTerm (lobReadSubstitutionPayload first - 1) =
      cantorRight (cantorRight (lobReadShiftPayload second - 1)) := by
    by_contra wrong
    exact rejected (by simp [lobQuantifierSubstitutionResult, wrong])
  obtain ⟨sort, mode, depth, termCode, sourceCode, targetCode,
      firstCode, correct⟩ :=
    lobReadSubstitutionPayload_of_sound first firstSound firstNonzero
  obtain ⟨cutoff, shiftSource, shiftTarget, secondCode,
      original, shiftSourceEq, shiftTargetEq⟩ :=
    lobReadShiftPayload_of_sound second secondSound secondNonzero
  have sortEq : sort = 0 := by
    simpa [firstCode, lobReadSubstitutionPayload_substitution,
      lobEdgeSort, cantorLeft_pair] using formulaSort
  have depthNonzero : depth ≠ 0 := by
    simpa [firstCode, lobReadSubstitutionPayload_substitution,
      lobEdgeDepth, cantorLeft_pair, cantorRight_pair] using nonzeroDepth
  have cutoffEq : cutoff = 0 := by
    simpa [secondCode, lobReadShiftPayload_shift,
      cantorLeft_pair] using zeroCutoff
  have termEq : termCode = shiftTarget := by
    simpa [firstCode, secondCode, lobReadSubstitutionPayload_substitution,
      lobReadShiftPayload_shift, lobEdgeTerm, cantorLeft_pair,
      cantorRight_pair] using matchingTerm
  have originalCorrect := correct
  obtain ⟨validMode, term, encodedTerm, _⟩ := correct
  have shifted : term = original.shift := by
    apply cantorEncode_injective
    change term.cantorCode = original.shift.cantorCode
    have codes : term.cantorCode =
        (cantorTermShiftAt cutoff original).cantorCode := by
      rw [← encodedTerm, termEq, shiftTargetEq]
    simpa [cutoffEq, cantorTermShiftAt_zero] using codes
  have formulaCorrect : lobSubstitutionCorrect 0 mode depth term.cantorCode
      sourceCode targetCode := by
    simpa only [sortEq, encodedTerm] using originalCorrect
  obtain ⟨source, target, sourceEq, targetEq, substitution⟩ :=
    lobSubstitutionCorrect_formula_parts mode depth term _ _ formulaCorrect
  cases depth with
  | zero => exact (depthNonzero rfl).elim
  | succ previousDepth =>
      have firstState : first = lobSubstitutionCode 0 mode (previousDepth + 1)
          original.shift.cantorCode source.cantorCode target.cantorCode + 1 := by
        rw [firstCode, sortEq, encodedTerm, shifted, sourceEq, targetEq]
      have secondState : second = lobShiftCode 0 original.cantorCode
          original.shift.cantorCode + 1 := by
        rw [secondCode, shiftSourceEq, shiftTargetEq, cutoffEq,
          cantorTermShiftAt_zero]
      have result := lobQuantifierSubstitutionResult_complete mode
        previousDepth original source target
      rw [← firstState, ← secondState] at result
      have universalEq : (Formula.universal source).substitute
          (lobSubstitutionReplacement mode previousDepth original) =
          Formula.universal target := by
        simp only [Formula.substitute, lobSubstitutionReplacement_underBinder]
        rw [← shifted, ← substitution]
      have nextCorrect : lobSubstitutionCorrect 0 mode previousDepth
          original.cantorCode (Formula.universal source).cantorCode
          (Formula.universal target).cantorCode := by
        simpa only [universalEq] using
          (lobSubstitutionCorrect_formula mode previousDepth validMode
            original (.universal source))
      exact Or.inr (Or.inr (Or.inl ⟨0, mode, previousDepth,
        original.cantorCode, (Formula.universal source).cantorCode,
        (Formula.universal target).cantorCode, result, nextCorrect⟩))


def lobRule (tag first second functionCode : Nat) : Nat :=
  if tag = 0 then lobMPCode first second
  else if tag = 1 then lobGenCode first
  else if tag = 2 then lobReflectCode first functionCode
  else if tag = 3 then lobCompositionNilResult first
  else if tag = 4 then
    lobCompositionConsResult (cantorPair first (cantorPair second functionCode))
  else if tag = 5 then
    lobCompositionAxiomResult (cantorPair first (cantorPair second functionCode))
  else if tag = 6 then lobShiftDataResult first
  else if tag = 7 then lobEdgeSubstitutionResult first
  else if lobBinaryTagKind tag < 6 then
    lobBinarySubstitutionResult (lobBinaryTagKind tag) first second
  else if tag = 12 then lobCallSubstitutionResult first second
  else if tag = 8 then lobNullarySubstitutionResult 1 first
  else if tag = 13 then lobNullarySubstitutionResult 2 first
  else if tag = 15 then lobNullarySubstitutionResult 0 first
  else if tag = 19 then lobUniversalEliminateResult first
  else if tag = 18 then lobQuantifierSubstitutionResult first second
  else if tag = 20 then lobEqualitySubstitutionResult first second
  else if tag = 21 then lobInductionResult first second
  else if 31 < tag then lobDataCode (tag - 32) + 1
  else 0

def lobRulePacked (tag children : Nat) : Nat :=
  lobRule tag (cantorLeft children) (cantorLeft (cantorRight children))
    (cantorRight (cantorRight children))

theorem lobRule_mp (first second functionCode : Nat) :
    lobRule 0 first second functionCode = lobMPCode first second := rfl

theorem lobRule_gen (first second functionCode : Nat) :
    lobRule 1 first second functionCode = lobGenCode first := rfl

theorem lobRule_reflect (first second functionCode : Nat) :
    lobRule 2 first second functionCode =
      lobReflectCode first functionCode := rfl

theorem lobRule_binary (tag first second functionCode : Nat)
    (high : 7 < tag) (binary : lobBinaryTagKind tag < 6) :
    lobRule tag first second functionCode =
      lobBinarySubstitutionResult (lobBinaryTagKind tag) first second := by
  have notZero : tag ≠ 0 := by omega
  have notOne : tag ≠ 1 := by omega
  have notTwo : tag ≠ 2 := by omega
  have notThree : tag ≠ 3 := by omega
  have notFour : tag ≠ 4 := by omega
  have notFive : tag ≠ 5 := by omega
  have notSix : tag ≠ 6 := by omega
  have notSeven : tag ≠ 7 := by omega
  simp [lobRule, notZero, notOne, notTwo, notThree, notFour,
    notFive, notSix, notSeven, binary]

theorem lobRule_binary_complete (tag mode depth : Nat) (term : Term)
    (firstSource firstTarget secondSource secondTarget functionCode : Nat)
    (high : 7 < tag)
    (validKind : 1 ≤ lobBinaryTagKind tag ∧ lobBinaryTagKind tag ≤ 5) :
    lobRule tag
        (lobSubstitutionCode (lobBinaryFirstSort (lobBinaryTagKind tag))
          mode depth term.cantorCode firstSource firstTarget + 1)
        (lobSubstitutionCode (lobBinarySecondSort (lobBinaryTagKind tag))
          mode depth term.cantorCode secondSource secondTarget + 1)
        functionCode =
      lobSubstitutionCode (lobBinaryOutputSort (lobBinaryTagKind tag))
        mode depth term.cantorCode
        (lobBinaryConstructorCode (lobBinaryTagKind tag)
          firstSource secondSource)
        (lobBinaryConstructorCode (lobBinaryTagKind tag)
          firstTarget secondTarget) + 1 := by
  rw [lobRule_binary tag _ _ functionCode high (by omega)]
  exact lobBinarySubstitutionResult_complete (lobBinaryTagKind tag)
    mode depth term firstSource firstTarget secondSource secondTarget validKind

theorem lobRule_call (first second functionCode : Nat) :
    lobRule 12 first second functionCode =
      lobCallSubstitutionResult first second := rfl

theorem lobRule_call_sound (first second functionCode : Nat)
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound (lobRule 12 first second functionCode) := by
  rw [lobRule_call]
  exact lobCallSubstitutionResult_sound first second firstSound

theorem lobRule_call_complete (mode depth : Nat) (term : Term)
    (function : PRCode) (source target : TermArgs) (functionCode : Nat) :
    lobRule 12
        (lobSubstitutionCode 2 mode depth term.cantorCode
          (cantorEncode source) (cantorEncode target) + 1)
        (lobDataCode (cantorEncode function) + 1) functionCode =
      lobSubstitutionCode 1 mode depth term.cantorCode
        (Term.call function source).cantorCode
        (Term.call function target).cantorCode + 1 := by
  rw [lobRule_call]
  exact lobCallSubstitutionResult_complete mode depth term function source target

theorem lobRule_successor (first second functionCode : Nat) :
    lobRule 9 first second functionCode =
      lobBinarySubstitutionResult 0 first second := rfl

theorem lobRule_successor_complete (mode depth : Nat) (term source target : Term)
    (functionCode : Nat) :
    lobRule 9
        (lobSubstitutionCode 1 mode depth term.cantorCode
          source.cantorCode target.cantorCode + 1)
        (lobSubstitutionCode 1 mode depth term.cantorCode
          source.cantorCode target.cantorCode + 1) functionCode =
      lobSubstitutionCode 1 mode depth term.cantorCode
        (Term.successor source).cantorCode
        (Term.successor target).cantorCode + 1 := by
  rw [lobRule_successor, lobBinarySubstitutionResult_successor]
  simpa only [↓reduceIte] using
    lobSuccessorSubstitutionResult_complete mode depth term source target

theorem lobRule_composition_nil (first second functionCode : Nat) :
    lobRule 3 first second functionCode = lobCompositionNilResult first := rfl

theorem lobRule_composition_cons (first second functionCode : Nat) :
    lobRule 4 first second functionCode =
      lobCompositionConsResult
        (cantorPair first (cantorPair second functionCode)) := rfl

theorem lobRule_composition_axiom (first second functionCode : Nat) :
    lobRule 5 first second functionCode =
      lobCompositionAxiomResult
        (cantorPair first (cantorPair second functionCode)) := rfl

theorem lobRule_shift (first second functionCode : Nat) :
    lobRule 6 first second functionCode = lobShiftDataResult first := rfl

theorem lobRule_shift_sound (first second functionCode : Nat) :
    lobAuxJudgmentSound (lobRule 6 first second functionCode) := by
  rw [lobRule_shift]
  exact lobShiftDataResult_sound first

theorem lobRule_shift_complete (cutoff : Nat) (term : Term)
    (second functionCode : Nat) :
    lobRule 6 (lobDataCode (cantorPair cutoff term.cantorCode) + 1)
        second functionCode =
      lobShiftCode cutoff term.cantorCode
        (cantorTermShiftAt cutoff term).cantorCode + 1 := by
  rw [lobRule_shift]
  exact lobShiftDataResult_complete cutoff term

theorem lobRule_edge (first second functionCode : Nat) :
    lobRule 7 first second functionCode = lobEdgeSubstitutionResult first := rfl

theorem lobRule_edge_sound (first second functionCode : Nat) :
    lobAuxJudgmentSound (lobRule 7 first second functionCode) := by
  rw [lobRule_edge]
  exact lobEdgeSubstitutionResult_sound first

theorem lobRule_edge_nullary_complete
    (sort mode depth : Nat) (term : Term)
    (validSort : sort ≤ 2) (validMode : mode ≤ 1)
    (second functionCode : Nat) :
    lobRule 7
        (lobDataCode (lobEdgeData sort mode depth term.cantorCode 0) + 1)
        second functionCode =
      lobSubstitutionCode sort mode depth term.cantorCode 0 0 + 1 := by
  rw [lobRule_edge]
  exact lobEdgeSubstitutionResult_nullary_complete
    sort mode depth term validSort validMode

theorem lobRule_edge_bound_complete
    (mode depth : Nat) (term : Term) (index : Nat)
    (validMode : mode ≤ 1) (second functionCode : Nat) :
    lobRule 7
        (lobDataCode (lobEdgeData 1 mode depth term.cantorCode
          (Term.bound index).cantorCode) + 1) second functionCode =
      lobSubstitutionCode 1 mode depth term.cantorCode
        (Term.bound index).cantorCode
        (lobSubstitutionReplacement mode depth term index).cantorCode + 1 := by
  rw [lobRule_edge]
  exact lobEdgeSubstitutionResult_bound_complete mode depth term index validMode

theorem lobRule_zero (first second functionCode : Nat) :
    lobRule 8 first second functionCode =
      lobNullarySubstitutionResult 1 first := rfl

theorem lobRule_nil (first second functionCode : Nat) :
    lobRule 13 first second functionCode =
      lobNullarySubstitutionResult 2 first := rfl

theorem lobRule_bottom (first second functionCode : Nat) :
    lobRule 15 first second functionCode =
      lobNullarySubstitutionResult 0 first := rfl

theorem lobRule_zero_complete (mode depth : Nat) (term : Term)
    (validMode : mode ≤ 1) (second functionCode : Nat) :
    lobRule 8
        (lobDataCode (cantorPair mode
          (cantorPair depth term.cantorCode)) + 1) second functionCode =
      lobSubstitutionCode 1 mode depth term.cantorCode 0 0 + 1 := by
  rw [lobRule_zero]
  exact lobNullarySubstitutionResult_complete 1 mode depth term validMode

theorem lobRule_nil_complete (mode depth : Nat) (term : Term)
    (validMode : mode ≤ 1) (second functionCode : Nat) :
    lobRule 13
        (lobDataCode (cantorPair mode
          (cantorPair depth term.cantorCode)) + 1) second functionCode =
      lobSubstitutionCode 2 mode depth term.cantorCode 0 0 + 1 := by
  rw [lobRule_nil]
  exact lobNullarySubstitutionResult_complete 2 mode depth term validMode

theorem lobRule_bottom_complete (mode depth : Nat) (term : Term)
    (validMode : mode ≤ 1) (second functionCode : Nat) :
    lobRule 15
        (lobDataCode (cantorPair mode
          (cantorPair depth term.cantorCode)) + 1) second functionCode =
      lobSubstitutionCode 0 mode depth term.cantorCode 0 0 + 1 := by
  rw [lobRule_bottom]
  exact lobNullarySubstitutionResult_complete 0 mode depth term validMode

theorem lobRule_quantifier (first second functionCode : Nat) :
    lobRule 18 first second functionCode =
      lobQuantifierSubstitutionResult first second := rfl

theorem lobRule_quantifier_sound (first second functionCode : Nat)
    (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second) :
    lobAuxJudgmentSound (lobRule 18 first second functionCode) := by
  rw [lobRule_quantifier]
  exact lobQuantifierSubstitutionResult_sound first second
    firstSound secondSound

theorem lobRule_quantifier_complete (mode depth : Nat)
    (term : Term) (source target : Formula) (functionCode : Nat) :
    lobRule 18
        (lobSubstitutionCode 0 mode (depth + 1) term.shift.cantorCode
          source.cantorCode target.cantorCode + 1)
        (lobShiftCode 0 term.cantorCode term.shift.cantorCode + 1)
        functionCode =
      lobSubstitutionCode 0 mode depth term.cantorCode
        (Formula.universal source).cantorCode
        (Formula.universal target).cantorCode + 1 := by
  rw [lobRule_quantifier]
  exact lobQuantifierSubstitutionResult_complete mode depth term source target

theorem lobRule_universalEliminate (first second functionCode : Nat) :
    lobRule 19 first second functionCode =
      lobUniversalEliminateResult first := rfl

theorem lobRule_universalEliminate_sound (first second functionCode : Nat)
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound (lobRule 19 first second functionCode) := by
  rw [lobRule_universalEliminate]
  exact lobUniversalEliminateResult_sound first firstSound

theorem lobRule_universalEliminate_complete (source : Formula) (term : Term)
    (second functionCode : Nat) :
    lobRule 19
        (lobSubstitutionCode 0 0 0 term.cantorCode
          source.cantorCode (source.instantiate term).cantorCode + 1)
        second functionCode =
      lobTheoremCode (AxiomCode.universalEliminate source term).formula.code + 1 := by
  rw [lobRule_universalEliminate]
  exact lobUniversalEliminateResult_complete source term

theorem lobRule_equality (first second functionCode : Nat) :
    lobRule 20 first second functionCode =
      lobEqualitySubstitutionResult first second := rfl

theorem lobRule_equality_sound (first second functionCode : Nat)
    (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second) :
    lobAuxJudgmentSound (lobRule 20 first second functionCode) := by
  rw [lobRule_equality]
  exact lobEqualitySubstitutionResult_sound first second firstSound secondSound

theorem lobRule_equality_complete (body : Formula)
    (first second : Term) (functionCode : Nat) :
    lobRule 20
        (lobSubstitutionCode 0 0 0 first.cantorCode
          body.cantorCode (body.instantiate first).cantorCode + 1)
        (lobSubstitutionCode 0 0 0 second.cantorCode
          body.cantorCode (body.instantiate second).cantorCode + 1)
        functionCode =
      lobTheoremCode
        (AxiomCode.equalitySubstitution body first second).formula.code + 1 := by
  rw [lobRule_equality]
  exact lobEqualitySubstitutionResult_complete body first second

theorem lobRule_induction (first second functionCode : Nat) :
    lobRule 21 first second functionCode =
      lobInductionResult first second := rfl

theorem lobRule_induction_sound (first second functionCode : Nat)
    (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second) :
    lobAuxJudgmentSound (lobRule 21 first second functionCode) := by
  rw [lobRule_induction]
  exact lobInductionResult_sound first second firstSound secondSound

theorem lobRule_induction_complete (body : Formula)
    (functionCode : Nat) :
    lobRule 21
        (lobSubstitutionCode 0 0 0 Term.zero.cantorCode
          body.cantorCode (body.instantiate .zero).cantorCode + 1)
        (lobSubstitutionCode 0 1 0
          (Term.successor (.bound 0)).cantorCode body.cantorCode
          (body.substitute atSuccessor).cantorCode + 1)
        functionCode =
      lobTheoremCode (AxiomCode.induction body).formula.code + 1 := by
  rw [lobRule_induction]
  exact lobInductionResult_complete body

theorem lobRule_composition_nil_sound (first second functionCode : Nat) :
    lobAuxJudgmentSound (lobRule 3 first second functionCode) := by
  rw [lobRule_composition_nil]
  exact lobCompositionNilResult_sound first

theorem lobRule_composition_cons_sound (first second functionCode : Nat)
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound (lobRule 4 first second functionCode) := by
  rw [lobRule_composition_cons]
  exact lobCompositionConsResult_sound first second functionCode firstSound

theorem lobRule_composition_axiom_sound (first second functionCode : Nat)
    (firstSound : lobAuxJudgmentSound first) :
    lobAuxJudgmentSound (lobRule 5 first second functionCode) := by
  rw [lobRule_composition_axiom]
  exact lobCompositionAxiomResult_sound first second functionCode firstSound

theorem lobRule_composition_nil_complete (arguments : TermArgs)
    (second functionCode : Nat) :
    lobRule 3 (lobDataCode (cantorEncode arguments) + 1)
        second functionCode =
      lobCompositionCode (cantorEncode arguments) 0 0 + 1 := by
  rw [lobRule_composition_nil]
  exact lobCompositionNilResult_complete arguments

theorem lobRule_composition_cons_complete
    (arguments : TermArgs) (functions : PRArgs) (function : PRCode)
    (functionCode : Nat) :
    lobRule 4
        (lobCompositionCode (cantorEncode arguments)
          (cantorEncode functions)
          (cantorEncode (functions.composed arguments)) + 1)
        (lobDataCode (cantorEncode function) + 1) functionCode =
      lobCompositionCode (cantorEncode arguments)
        (cantorEncode (PRArgs.cons function functions))
        (cantorEncode ((PRArgs.cons function functions).composed arguments)) + 1 := by
  rw [lobRule_composition_cons]
  exact lobCompositionConsResult_complete arguments functions function _ _ _
    rfl (lobReadDataPayload_data _)

theorem lobRule_composition_axiom_complete
    (arguments : TermArgs) (functions : PRArgs) (outer : PRCode)
    (arity functionCode : Nat) :
    lobRule 5
        (lobCompositionCode (cantorEncode arguments)
          (cantorEncode functions)
          (cantorEncode (functions.composed arguments)) + 1)
        (lobDataCode (cantorPair (cantorEncode outer) arity) + 1)
        functionCode =
      lobTheoremCode
        (AxiomCode.primitiveComposition outer functions arity arguments).formula.code + 1 := by
  rw [lobRule_composition_axiom]
  exact lobCompositionAxiomResult_complete
    arguments functions outer arity _ _ _ rfl (lobReadDataPayload_data _)

theorem lobRule_data (raw first second functionCode : Nat) :
    lobRule (raw + 32) first second functionCode = lobDataCode raw + 1 := by
  have large : 31 < raw + 32 := by omega
  have notOne : raw + 32 ≠ 1 := by omega
  have notTwo : raw + 32 ≠ 2 := by omega
  have notThree : raw + 32 ≠ 3 := by omega
  have notFour : raw + 32 ≠ 4 := by omega
  have notFive : raw + 32 ≠ 5 := by omega
  have notSix : raw + 32 ≠ 6 := by omega
  have notSeven : raw + 32 ≠ 7 := by omega
  have notEight : raw + 32 ≠ 8 := by omega
  have notTwelve : raw + 32 ≠ 12 := by omega
  have notThirteen : raw + 32 ≠ 13 := by omega
  have notFifteen : raw + 32 ≠ 15 := by omega
  have notEighteen : raw + 32 ≠ 18 := by omega
  have notNineteen : raw + 32 ≠ 19 := by omega
  have notBinary : ¬ lobBinaryTagKind (raw + 32) < 6 := by
    unfold lobBinaryTagKind
    split_ifs <;> omega
  simp [lobRule, notOne, notTwo, notThree, notFour, notFive, notSix,
    notSeven, notBinary,
    notEight, notTwelve, notThirteen, notFifteen, notEighteen,
    notNineteen, large]

theorem lobRule_data_sound (raw first second functionCode : Nat) :
    lobAuxJudgmentSound (lobRule (raw + 32) first second functionCode) := by
  rw [lobRule_data]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨raw, rfl⟩))))

theorem lobRule_high_sound (tag first second functionCode : Nat)
    (high : 3 ≤ tag) (firstSound : lobAuxJudgmentSound first)
    (secondSound : lobAuxJudgmentSound second) :
    lobAuxJudgmentSound (lobRule tag first second functionCode) := by
  by_cases isNil : tag = 3
  · subst tag
    exact lobRule_composition_nil_sound first second functionCode
  by_cases isCons : tag = 4
  · subst tag
    exact lobRule_composition_cons_sound first second functionCode firstSound
  by_cases isAxiom : tag = 5
  · subst tag
    exact lobRule_composition_axiom_sound first second functionCode firstSound
  by_cases isShift : tag = 6
  · subst tag
    exact lobRule_shift_sound first second functionCode
  by_cases isEdge : tag = 7
  · subst tag
    exact lobRule_edge_sound first second functionCode
  by_cases isBinary : lobBinaryTagKind tag < 6
  · have notZero : tag ≠ 0 := by omega
    have notOne : tag ≠ 1 := by omega
    have notTwo : tag ≠ 2 := by omega
    have same : lobRule tag first second functionCode =
        lobBinarySubstitutionResult (lobBinaryTagKind tag) first second := by
      simp [lobRule, notZero, notOne, notTwo, isNil, isCons,
        isAxiom, isShift, isEdge, isBinary]
    rw [same]
    exact lobBinarySubstitutionResult_sound _ _ _ firstSound secondSound
  by_cases isCall : tag = 12
  · subst tag
    exact lobRule_call_sound first second functionCode firstSound
  by_cases isZero : tag = 8
  · subst tag
    rw [lobRule_zero]
    exact lobNullarySubstitutionResult_sound 1 first (by omega)
  by_cases isNilArguments : tag = 13
  · subst tag
    rw [lobRule_nil]
    exact lobNullarySubstitutionResult_sound 2 first (by omega)
  by_cases isBottom : tag = 15
  · subst tag
    rw [lobRule_bottom]
    exact lobNullarySubstitutionResult_sound 0 first (by omega)
  by_cases isUA : tag = 19
  · subst tag
    exact lobRule_universalEliminate_sound first second functionCode firstSound
  by_cases isQuantifier : tag = 18
  · subst tag
    exact lobRule_quantifier_sound first second functionCode
      firstSound secondSound
  by_cases isEquality : tag = 20
  · subst tag
    exact lobRule_equality_sound first second functionCode firstSound secondSound
  by_cases isInduction : tag = 21
  · subst tag
    exact lobRule_induction_sound first second functionCode firstSound secondSound
  by_cases isData : 31 < tag
  · have raw : tag - 32 + 32 = tag := by omega
    rw [← raw]
    exact lobRule_data_sound (tag - 32) first second functionCode
  · have notZero : tag ≠ 0 := by omega
    have notOne : tag ≠ 1 := by omega
    have notTwo : tag ≠ 2 := by omega
    exact Or.inl (by simp [lobRule, notZero, notOne, notTwo,
      isNil, isCons, isAxiom, isShift, isEdge, isZero, isNilArguments,
      isBinary, isCall, isBottom, isUA, isQuantifier, isEquality,
      isInduction, isData])

theorem lobRule_mp_sound (premise conclusion : Formula)
    (functionCode : Nat) (implication : Provable (.implies premise conclusion))
    (proved : Provable premise) :
    lobRule 0
      (lobTheoremCode (Formula.implies premise conclusion).code + 1)
      (lobTheoremCode premise.code + 1) functionCode =
        lobTheoremCode conclusion.code + 1 ∧ Provable conclusion := by
  rw [lobRule_mp]
  exact ⟨lobMPCode_implies premise conclusion, provable_mp implication proved⟩

theorem lobRule_mp_local (implication premise : Formula) (functionCode : Nat)
    (provedImplication : Provable implication) (provedPremise : Provable premise) :
    lobRule 0 (lobTheoremCode implication.code + 1)
      (lobTheoremCode premise.code + 1) functionCode = 0 ∨
      ∃ conclusion : Formula,
        lobRule 0 (lobTheoremCode implication.code + 1)
          (lobTheoremCode premise.code + 1) functionCode =
            lobTheoremCode conclusion.code + 1 ∧ Provable conclusion := by
  rw [lobRule_mp, lobMPCode_correct]
  cases result : concludeImplication (some implication) (some premise) with
  | none => exact Or.inl rfl
  | some conclusion =>
      apply Or.inr
      refine ⟨conclusion, rfl, ?_⟩
      obtain ⟨firstProof, firstResult⟩ := provedImplication
      obtain ⟨secondProof, secondResult⟩ := provedPremise
      exact ⟨.modusPonens firstProof secondProof,
        by simpa [Proof.conclusion, firstResult, secondResult] using result⟩

theorem lobRule_gen_sound (formula : Formula) (second functionCode : Nat)
    (proved : Provable formula) :
    lobRule 1 (lobTheoremCode formula.code + 1) second functionCode =
      lobTheoremCode (Formula.universal formula).code + 1 ∧
        Provable (.universal formula) := by
  rw [lobRule_gen]
  exact ⟨lobGenCode_universal formula, provable_universal proved⟩

theorem lobRule_reflect_sound (function : PRCode)
    (wellFormed : function.WellFormed) (binary : function.arity = 2)
    (formula : Formula) (witness second : Nat)
    (accepted : function.eval [witness, function.code] =
      lobTheoremCode formula.code + 1) :
    lobRule 2 (lobTheoremCode formula.code + 1) second function.code =
      lobTheoremCode (lobBoxBy function formula).code + 1 ∧
        Provable (lobBoxBy function formula) := by
  rw [lobRule_reflect]
  exact ⟨lobReflectCode_box function formula,
    lobBoxBy_numeric_witness function wellFormed binary formula witness accepted⟩

theorem lobRulePacked_pair (tag first second functionCode : Nat) :
    lobRulePacked tag (cantorPair first (cantorPair second functionCode)) =
      lobRule tag first second functionCode := by
  simp [lobRulePacked, cantorLeft_pair, cantorRight_pair]

theorem lobRulePacked_primrec : Primrec₂ lobRulePacked := by
  have first : Primrec (fun input : Nat × Nat =>
      cantorLeft input.2) := cantorLeft_primrec.comp Primrec.snd
  have second : Primrec (fun input : Nat × Nat =>
      cantorLeft (cantorRight input.2)) :=
    cantorLeft_primrec.comp (cantorRight_primrec.comp Primrec.snd)
  have functionCode : Primrec (fun input : Nat × Nat =>
      cantorRight (cantorRight input.2)) :=
    cantorRight_primrec.comp (cantorRight_primrec.comp Primrec.snd)
  have mp : Primrec (fun input : Nat × Nat =>
      lobMPCode (cantorLeft input.2)
        (cantorLeft (cantorRight input.2))) :=
    lobMPCode_primrec.comp first second
  have gen : Primrec (fun input : Nat × Nat =>
      lobGenCode (cantorLeft input.2)) :=
    lobGenCode_primrec.comp first
  have reflect : Primrec (fun input : Nat × Nat =>
      lobReflectCode (cantorLeft input.2)
        (cantorRight (cantorRight input.2))) :=
    lobReflectCode_primrec.comp first functionCode
  have nil : Primrec (fun input : Nat × Nat =>
      lobCompositionNilResult (cantorLeft input.2)) :=
    lobCompositionNilResult_primrec.comp first
  have cons : Primrec (fun input : Nat × Nat =>
      lobCompositionConsResult input.2) :=
    lobCompositionConsResult_primrec.comp Primrec.snd
  have compositionAxiom : Primrec (fun input : Nat × Nat =>
      lobCompositionAxiomResult input.2) :=
    lobCompositionAxiomResult_primrec.comp Primrec.snd
  have shift : Primrec (fun input : Nat × Nat =>
      lobShiftDataResult (cantorLeft input.2)) :=
    lobShiftDataResult_primrec.comp first
  have edge : Primrec (fun input : Nat × Nat =>
      lobEdgeSubstitutionResult (cantorLeft input.2)) :=
    lobEdgeSubstitutionResult_primrec.comp first
  have binaryKind : Primrec (fun input : Nat × Nat =>
      lobBinaryTagKind input.1) :=
    lobBinaryTagKind_primrec.comp Primrec.fst
  have binaryResult : Primrec (fun input : Nat × Nat =>
      lobBinarySubstitutionResult (lobBinaryTagKind input.1)
        (cantorLeft input.2) (cantorLeft (cantorRight input.2))) :=
    lobBinarySubstitutionResult_primrec.comp
      (Primrec.pair binaryKind (Primrec.pair first second))
  have callResult : Primrec (fun input : Nat × Nat =>
      lobCallSubstitutionResult (cantorLeft input.2)
        (cantorLeft (cantorRight input.2))) :=
    lobCallSubstitutionResult_primrec.comp first second
  have zeroResult : Primrec (fun input : Nat × Nat =>
      lobNullarySubstitutionResult 1 (cantorLeft input.2)) :=
    lobNullarySubstitutionResult_primrec.comp (Primrec.const 1) first
  have nilArguments : Primrec (fun input : Nat × Nat =>
      lobNullarySubstitutionResult 2 (cantorLeft input.2)) :=
    lobNullarySubstitutionResult_primrec.comp (Primrec.const 2) first
  have bottom : Primrec (fun input : Nat × Nat =>
      lobNullarySubstitutionResult 0 (cantorLeft input.2)) :=
    lobNullarySubstitutionResult_primrec.comp (Primrec.const 0) first
  have universalEliminate : Primrec (fun input : Nat × Nat =>
      lobUniversalEliminateResult (cantorLeft input.2)) :=
    lobUniversalEliminateResult_primrec.comp first
  have quantifier : Primrec (fun input : Nat × Nat =>
      lobQuantifierSubstitutionResult (cantorLeft input.2)
        (cantorLeft (cantorRight input.2))) :=
    lobQuantifierSubstitutionResult_primrec.comp first second
  have equality : Primrec (fun input : Nat × Nat =>
      lobEqualitySubstitutionResult (cantorLeft input.2)
        (cantorLeft (cantorRight input.2))) :=
    lobEqualitySubstitutionResult_primrec.comp first second
  have induction : Primrec (fun input : Nat × Nat =>
      lobInductionResult (cantorLeft input.2)
        (cantorLeft (cantorRight input.2))) :=
    lobInductionResult_primrec.comp first second
  have data : Primrec (fun input : Nat × Nat =>
      lobDataCode (input.1 - 32) + 1) :=
    Primrec.succ.comp (lobDataCode_primrec.comp
      (Primrec.nat_sub.comp Primrec.fst (Primrec.const 32)))
  have isMP : PrimrecPred (fun input : Nat × Nat => input.1 = 0) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have isGen : PrimrecPred (fun input : Nat × Nat => input.1 = 1) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 1)
  have isReflect : PrimrecPred (fun input : Nat × Nat => input.1 = 2) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 2)
  have isNil : PrimrecPred (fun input : Nat × Nat => input.1 = 3) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 3)
  have isCons : PrimrecPred (fun input : Nat × Nat => input.1 = 4) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 4)
  have isCompositionAxiom : PrimrecPred
      (fun input : Nat × Nat => input.1 = 5) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 5)
  have isShift : PrimrecPred (fun input : Nat × Nat => input.1 = 6) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 6)
  have isEdge : PrimrecPred (fun input : Nat × Nat => input.1 = 7) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 7)
  have isBinary : PrimrecPred (fun input : Nat × Nat =>
      lobBinaryTagKind input.1 < 6) :=
    Primrec.nat_lt.comp binaryKind (Primrec.const 6)
  have isCall : PrimrecPred (fun input : Nat × Nat => input.1 = 12) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 12)
  have isZero : PrimrecPred (fun input : Nat × Nat => input.1 = 8) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 8)
  have isNilArguments : PrimrecPred
      (fun input : Nat × Nat => input.1 = 13) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 13)
  have isBottom : PrimrecPred (fun input : Nat × Nat => input.1 = 15) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 15)
  have isUA : PrimrecPred (fun input : Nat × Nat => input.1 = 19) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 19)
  have isQuantifier : PrimrecPred (fun input : Nat × Nat => input.1 = 18) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 18)
  have isEquality : PrimrecPred (fun input : Nat × Nat => input.1 = 20) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 20)
  have isInduction : PrimrecPred (fun input : Nat × Nat => input.1 = 21) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 21)
  have isData : PrimrecPred (fun input : Nat × Nat => 31 < input.1) :=
    Primrec.nat_lt.comp (Primrec.const 31) Primrec.fst
  have high : Primrec (fun input : Nat × Nat =>
      if input.1 = 8 then lobNullarySubstitutionResult 1 (cantorLeft input.2)
      else if input.1 = 13 then lobNullarySubstitutionResult 2 (cantorLeft input.2)
      else if input.1 = 15 then lobNullarySubstitutionResult 0 (cantorLeft input.2)
      else if input.1 = 19 then lobUniversalEliminateResult (cantorLeft input.2)
      else if input.1 = 18 then
        lobQuantifierSubstitutionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if input.1 = 20 then
        lobEqualitySubstitutionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if input.1 = 21 then
        lobInductionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if 31 < input.1 then lobDataCode (input.1 - 32) + 1
      else 0) :=
    Primrec.ite isZero zeroResult (Primrec.ite isNilArguments nilArguments
      (Primrec.ite isBottom bottom (Primrec.ite isUA universalEliminate
        (Primrec.ite isQuantifier quantifier
          (Primrec.ite isEquality equality
            (Primrec.ite isInduction induction
              (Primrec.ite isData data (Primrec.const 0))))))))
  have highCall : Primrec (fun input : Nat × Nat =>
      if input.1 = 12 then
        lobCallSubstitutionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if input.1 = 8 then lobNullarySubstitutionResult 1 (cantorLeft input.2)
      else if input.1 = 13 then lobNullarySubstitutionResult 2 (cantorLeft input.2)
      else if input.1 = 15 then lobNullarySubstitutionResult 0 (cantorLeft input.2)
      else if input.1 = 19 then lobUniversalEliminateResult (cantorLeft input.2)
      else if input.1 = 18 then
        lobQuantifierSubstitutionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if input.1 = 20 then
        lobEqualitySubstitutionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if input.1 = 21 then
        lobInductionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if 31 < input.1 then lobDataCode (input.1 - 32) + 1
      else 0) := Primrec.ite isCall callResult high
  have highBinary : Primrec (fun input : Nat × Nat =>
      if lobBinaryTagKind input.1 < 6 then
        lobBinarySubstitutionResult (lobBinaryTagKind input.1)
          (cantorLeft input.2) (cantorLeft (cantorRight input.2))
      else if input.1 = 12 then
        lobCallSubstitutionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if input.1 = 8 then lobNullarySubstitutionResult 1 (cantorLeft input.2)
      else if input.1 = 13 then lobNullarySubstitutionResult 2 (cantorLeft input.2)
      else if input.1 = 15 then lobNullarySubstitutionResult 0 (cantorLeft input.2)
      else if input.1 = 19 then lobUniversalEliminateResult (cantorLeft input.2)
      else if input.1 = 18 then
        lobQuantifierSubstitutionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if input.1 = 20 then
        lobEqualitySubstitutionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if input.1 = 21 then
        lobInductionResult (cantorLeft input.2)
          (cantorLeft (cantorRight input.2))
      else if 31 < input.1 then lobDataCode (input.1 - 32) + 1
      else 0) := Primrec.ite isBinary binaryResult highCall
  exact ((Primrec.ite isMP mp
    (Primrec.ite isGen gen
      (Primrec.ite isReflect reflect
        (Primrec.ite isNil nil
          (Primrec.ite isCons cons
            (Primrec.ite isCompositionAxiom compositionAxiom
              (Primrec.ite isShift shift
                (Primrec.ite isEdge edge highBinary)))))))).to₂).of_eq
        (fun tag children => by
          have normalized : cantorPair (cantorLeft children)
              (cantorPair (cantorLeft (cantorRight children))
                (cantorRight (cantorRight children))) = children := by
            rw [cantorPair_left_right (cantorRight children),
              cantorPair_left_right children]
          simp only [lobRulePacked, lobRule, normalized])

noncomputable def lobRulePackedProgram : PRCode :=
  (PRCode.from_primrec_binary lobRulePacked_primrec).choose

theorem lobRulePackedProgram_wellFormed :
    lobRulePackedProgram.WellFormed :=
  (PRCode.from_primrec_binary lobRulePacked_primrec).choose_spec.1

theorem lobRulePackedProgram_arity :
    lobRulePackedProgram.arity = 2 :=
  (PRCode.from_primrec_binary lobRulePacked_primrec).choose_spec.2.1

theorem lobRulePackedProgram_eval (tag children : Nat) :
    lobRulePackedProgram.eval [tag, children] = lobRulePacked tag children :=
  (PRCode.from_primrec_binary lobRulePacked_primrec).choose_spec.2.2
    tag children

def lobRuleInnerArgumentsProgram : PRCode :=
  .composition cantorPairCode
    (.cons (.projection 4 2) (.cons (.projection 4 3) .nil)) 4

def lobRuleArgumentsProgram : PRCode :=
  .composition cantorPairCode
    (.cons (.projection 4 1) (.cons lobRuleInnerArgumentsProgram .nil)) 4

noncomputable def lobRuleProgram : PRCode :=
  .composition lobRulePackedProgram
    (.cons (.projection 4 0) (.cons lobRuleArgumentsProgram .nil)) 4

theorem lobRuleInnerArgumentsProgram_wellFormed :
    lobRuleInnerArgumentsProgram.WellFormed := by
  refine ⟨cantorPairCode_wellFormed, rfl, ?_⟩
  simp [PRArgs.WellFormed, PRCode.WellFormed, PRCode.arity]

theorem lobRuleArgumentsProgram_wellFormed :
    lobRuleArgumentsProgram.WellFormed := by
  refine ⟨cantorPairCode_wellFormed, rfl, ?_⟩
  exact ⟨by simp [PRCode.WellFormed], rfl,
    lobRuleInnerArgumentsProgram_wellFormed,
    rfl, trivial⟩

theorem lobRuleProgram_wellFormed : lobRuleProgram.WellFormed := by
  refine ⟨lobRulePackedProgram_wellFormed,
    lobRulePackedProgram_arity.symm, ?_⟩
  exact ⟨by simp [PRCode.WellFormed], rfl,
    lobRuleArgumentsProgram_wellFormed,
    rfl, trivial⟩

theorem lobRuleProgram_arity : lobRuleProgram.arity = 4 := rfl

theorem lobRuleProgram_eval
    (tag first second functionCode : Nat) :
    lobRuleProgram.eval [tag, first, second, functionCode] =
      lobRule tag first second functionCode := by
  simp only [lobRuleProgram, lobRuleArgumentsProgram,
    lobRuleInnerArgumentsProgram, PRCode.eval, PRArgs.eval,
    Option.getD_some, List.getElem?_cons_zero,
    List.getElem?_cons_succ]
  rw [cantorPairCode_eval, cantorPairCode_eval,
    lobRulePackedProgram_eval, lobRulePacked_pair]

def lobLeafRule (axiomCode : Nat) : Nat :=
  let treeCode := bitToCantorCode axiomCode
  if cantorTaggedValid cantorTermValid 6 treeCode then
    lobWriteTheoremCode (lobConclusionToBit
      (cantorZeroNotSuccessorCode (cantorRight (treeCode / 2))))
  else 0

theorem lobLeafRule_primrec : Primrec lobLeafRule := by
  have valid : Primrec (fun axiomCode : Nat =>
      cantorTaggedValid cantorTermValid 6
        (bitToCantorCode axiomCode)) :=
    (cantorUnaryTermAxiomValid_primrec 6).comp bitToCantorCode_primrec
  have checked : PrimrecPred (fun axiomCode : Nat =>
      cantorTaggedValid cantorTermValid 6
        (bitToCantorCode axiomCode) = true) :=
    Primrec.eq.comp valid (Primrec.const true)
  have body : Primrec (fun axiomCode : Nat =>
      cantorRight (bitToCantorCode axiomCode / 2)) :=
    cantorRight_primrec.comp
      (Primrec.nat_div.comp bitToCantorCode_primrec (Primrec.const 2))
  have result : Primrec (fun axiomCode : Nat =>
      lobWriteTheoremCode (lobConclusionToBit
        (cantorZeroNotSuccessorCode
          (cantorRight (bitToCantorCode axiomCode / 2))))) :=
    lobWriteTheoremCode_primrec.comp
      (lobConclusionToBit_primrec.comp
        (cantorZeroNotSuccessorCode_primrec.comp body))
  exact (Primrec.ite checked result (Primrec.const 0)).of_eq
    (fun _ => rfl)

noncomputable def lobLeafRuleProgram : PRCode :=
  (PRCode.from_primrec_unary lobLeafRule_primrec).choose

theorem lobLeafRuleProgram_wellFormed : lobLeafRuleProgram.WellFormed :=
  (PRCode.from_primrec_unary lobLeafRule_primrec).choose_spec.1

theorem lobLeafRuleProgram_arity : lobLeafRuleProgram.arity = 1 :=
  (PRCode.from_primrec_unary lobLeafRule_primrec).choose_spec.2.1

theorem lobLeafRuleProgram_eval (axiomCode : Nat) :
    lobLeafRuleProgram.eval [axiomCode] = lobLeafRule axiomCode :=
  (PRCode.from_primrec_unary lobLeafRule_primrec).choose_spec.2.2 axiomCode

theorem lobLeafRule_zeroNotSuccessor (term : Term) :
    lobLeafRule (AxiomCode.zeroNotSuccessor term).code =
      lobTheoremCode (AxiomCode.zeroNotSuccessor term).formula.code + 1 := by
  have converted : bitToCantorCode (AxiomCode.zeroNotSuccessor term).code =
      cantorTreeCode (.node (.leaf 6) term.toTree) := by
    exact bitToCantorCode_of_tree _
  have valid : cantorTaggedValid cantorTermValid 6
      (cantorTreeCode (.node (.leaf 6) term.toTree)) = true := by
    rw [cantorZeroNotSuccessorAxiomValid_tag]
    simp [AxiomCode.ofTree, Term.ofTree_toTree]
  have body : cantorRight
      (cantorTreeCode (.node (.leaf 6) term.toTree) / 2) =
        term.cantorCode := by
    have half : cantorTreeCode (.node (.leaf 6) term.toTree) / 2 =
        cantorPair (cantorTreeCode (.leaf 6)) (cantorTreeCode term.toTree) := by
      simp only [cantorTreeCode]
      omega
    rw [half, cantorRight_pair]
    rfl
  have computed : cantorZeroNotSuccessorCode term.cantorCode =
      (AxiomCode.zeroNotSuccessor term).formula.cantorCode + 1 := by
    simpa [cantorConclusionCode, Proof.conclusion] using
      (cantorZeroNotSuccessorCode_correct term)
  simp only [lobLeafRule, converted, valid, ite_true, body, computed,
    lobConclusionToBit_formula, lobWriteTheoremCode_theorem]

theorem lobLeafRule_nonzero_certificate (axiomCode : Nat)
    (accepted : lobLeafRule axiomCode ≠ 0) :
    ∃ term : Term, axiomCode = (AxiomCode.zeroNotSuccessor term).code := by
  let tree := cantorTreeOf (bitToCantorCode axiomCode)
  have encoded : bitToCantorCode axiomCode = cantorTreeCode tree := by
    dsimp [tree]
    exact (cantorTreeCode_of _).symm
  have certified : cantorTaggedValid cantorTermValid 6
      (cantorTreeCode tree) = true := by
    by_contra rejected
    have falseCheck : cantorTaggedValid cantorTermValid 6
        (cantorTreeCode tree) = false := by
      cases check : cantorTaggedValid cantorTermValid 6
          (cantorTreeCode tree) <;> simp_all
    have zeroResult : lobLeafRule axiomCode = 0 := by
      simp [lobLeafRule, encoded, falseCheck]
    exact accepted zeroResult
  have termCorrect : ∀ body,
      cantorTermValid (cantorTreeCode body) = (Term.ofTree body).isSome := by
    intro body
    simpa only [cantorTreeOf_code] using
      cantorTermValid_correct (cantorTreeCode body)
  have classified := cantorTaggedValid_correct cantorTermValid
    (fun body => (Term.ofTree body).isSome) termCorrect 6 tree
  rw [certified] at classified
  cases shape : tree with
  | leaf _ => simp [shape] at classified
  | node first body =>
      rw [shape] at classified encoded
      cases first with
      | node _ _ => simp at classified
      | leaf foundTag =>
          by_cases matched : foundTag = 6
          · subst foundTag
            simp at classified
            cases decoded : Term.ofTree body with
            | none => simp [decoded] at classified
            | some term =>
                have canonical : term.toTree = body :=
                  Term.toTree_of_ofTree term body decoded
                refine ⟨term, ?_⟩
                calc
                  axiomCode = cantorToBitCode
                      (bitToCantorCode axiomCode) :=
                    (bitToCantorCode_right_inverse axiomCode).symm
                  _ = cantorToBitCode
                      (cantorTreeCode (.node (.leaf 6) term.toTree)) := by
                    simp only [encoded, canonical]
                  _ = (AxiomCode.zeroNotSuccessor term).code :=
                    cantorToBitCode_of_tree _
          · simp [matched] at classified

theorem lobLeafRule_sound (axiomCode : Nat)
    (accepted : lobLeafRule axiomCode ≠ 0) :
    ∃ formula : Formula,
      lobLeafRule axiomCode = lobTheoremCode formula.code + 1 ∧
        Provable formula := by
  obtain ⟨term, rfl⟩ := lobLeafRule_nonzero_certificate axiomCode accepted
  exact ⟨(AxiomCode.zeroNotSuccessor term).formula,
    lobLeafRule_zeroNotSuccessor term,
    provable_axiom (.zeroNotSuccessor term)⟩

theorem lobLeafRule_rejects_reflexivity :
    lobLeafRule (AxiomCode.equalityReflexive .zero).code = 0 := by
  have converted :
      bitToCantorCode (AxiomCode.equalityReflexive .zero).code =
        cantorTreeCode (.node (.leaf 3) Term.zero.toTree) :=
    bitToCantorCode_of_tree _
  have mismatch : cantorTaggedValid cantorTermValid 6
      (bitToCantorCode (AxiomCode.equalityReflexive .zero).code) = false := by
    rw [converted]
    simpa using (cantorTaggedValid_correct cantorTermValid
      (fun body => cantorTermValid (cantorTreeCode body))
      (fun _ => rfl) 6 (.node (.leaf 3) Term.zero.toTree))
  simp [lobLeafRule, mismatch]

theorem lobLeafRule_not_complete :
    ¬∀ code : AxiomCode,
      lobLeafRule code.code = lobTheoremCode code.formula.code + 1 := by
  intro complete
  have rejected := lobLeafRule_rejects_reflexivity
  have accepted := complete (.equalityReflexive .zero)
  omega

def lobDataLeafRule (raw : Nat) : Nat :=
  lobDataCode raw + 1

theorem lobDataLeafRule_primrec : Primrec lobDataLeafRule :=
  (Primrec.succ.comp lobDataCode_primrec).of_eq (fun _ => rfl)

noncomputable def lobDataLeafProgram : PRCode :=
  (PRCode.from_primrec_unary lobDataLeafRule_primrec).choose

theorem lobDataLeafProgram_wellFormed : lobDataLeafProgram.WellFormed :=
  (PRCode.from_primrec_unary lobDataLeafRule_primrec).choose_spec.1

theorem lobDataLeafProgram_arity : lobDataLeafProgram.arity = 1 :=
  (PRCode.from_primrec_unary lobDataLeafRule_primrec).choose_spec.2.1

theorem lobDataLeafProgram_eval (raw : Nat) :
    lobDataLeafProgram.eval [raw] = lobDataCode raw + 1 :=
  (PRCode.from_primrec_unary lobDataLeafRule_primrec).choose_spec.2.2 raw

theorem lobDataLeafRule_sound (raw : Nat) :
    lobAuxJudgmentSound (lobDataLeafRule raw) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨raw, rfl⟩))))

def lobGeneralAxiomLeaf (axiomCode : Nat) : Nat :=
  let cantorCode := bitToCantorCode axiomCode
  if cantorAxiomValidCandidate cantorCode then
    lobWriteTheoremCode (lobConclusionToBit (cantorAxiomState cantorCode - 1))
  else 0

theorem lobGeneralAxiomLeaf_primrec_of_state
    (primitive : Primrec cantorAxiomState) : Primrec lobGeneralAxiomLeaf := by
  have valid : Primrec (fun axiomCode : Nat =>
      cantorAxiomValidCandidate (bitToCantorCode axiomCode)) :=
    cantorAxiomValidCandidate_primrec.comp bitToCantorCode_primrec
  have checked : PrimrecPred (fun axiomCode : Nat =>
      cantorAxiomValidCandidate (bitToCantorCode axiomCode) = true) :=
    Primrec.eq.comp valid (Primrec.const true)
  have state : Primrec (fun axiomCode : Nat =>
      cantorAxiomState (bitToCantorCode axiomCode)) :=
    primitive.comp bitToCantorCode_primrec
  have previous : Primrec (fun axiomCode : Nat =>
      cantorAxiomState (bitToCantorCode axiomCode) - 1) :=
    Primrec.nat_sub.comp state (Primrec.const 1)
  have result : Primrec (fun axiomCode : Nat =>
      lobWriteTheoremCode (lobConclusionToBit
        (cantorAxiomState (bitToCantorCode axiomCode) - 1))) :=
    lobWriteTheoremCode_primrec.comp
      (lobConclusionToBit_primrec.comp previous)
  exact (Primrec.ite checked result (Primrec.const 0)).of_eq
    (fun _ => rfl)

private def lobCandidateDisjunction (number : Nat) : Bool :=
  ([cantorWeakenAxiomValid,
    cantorDistributeAxiomValid,
    fun number => cantorTaggedValid cantorFormulaValid 2 number,
    fun number => cantorTaggedValid cantorTermValid 3 number,
    cantorEqualitySubstitutionAxiomValid,
    cantorUniversalEliminateAxiomValid,
    fun number => cantorTaggedValid cantorTermValid 6 number,
    cantorBinaryAxiomValid 7 cantorTermValid cantorTermValid,
    fun number => cantorTaggedValid cantorTermValid 8 number,
    cantorBinaryAxiomValid 9 cantorTermValid cantorTermValid,
    fun number => cantorTaggedValid cantorTermValid 10 number,
    cantorBinaryAxiomValid 11 cantorTermValid cantorTermValid,
    cantorBinaryAxiomValid 12 cantorLeafShape cantorTermArgsValid,
    fun number => cantorTaggedValid cantorTermArgsValid 13 number,
    cantorPrimitiveProjectionAxiomValid,
    cantorPrimitiveCompositionAxiomValid,
    cantorPrimitiveRecursionZeroAxiomValid,
    cantorPrimitiveRecursionSuccessorAxiomValid,
    fun number => cantorTaggedValid cantorFormulaValid 18 number,
    cantorBinaryAxiomValid 19 cantorFormulaValid cantorFormulaValid] :
      List (Nat → Bool)).foldr (fun check rest => check number || rest) false

private theorem lobCandidateDisjunction_eq (number : Nat) :
    cantorAxiomValidCandidate number = lobCandidateDisjunction number := rfl

theorem lobGeneralAxiomLeaf_candidate_complete (code : AxiomCode) :
    cantorAxiomValidCandidate (cantorTreeCode code.toTree) = true := by
  cases code <;>
    (change cantorAxiomValidCandidate (cantorTreeCode (.node (.leaf _) _)) = true
     rw [lobCandidateDisjunction_eq]
     simp [lobCandidateDisjunction, AxiomCode.ofTree,
       cantorWeakenAxiomValid_tag, cantorDistributeAxiomValid_tag,
       cantorDoubleNegationAxiomValid_tag, cantorEqualityReflexiveAxiomValid_tag,
       cantorEqualitySubstitutionAxiomValid_tag, cantorUniversalEliminateAxiomValid_tag,
       cantorZeroNotSuccessorAxiomValid_tag, cantorSuccessorInjectiveAxiomValid_tag,
       cantorAdditionZeroAxiomValid_tag, cantorAdditionSuccessorAxiomValid_tag,
       cantorMultiplicationZeroAxiomValid_tag, cantorMultiplicationSuccessorAxiomValid_tag,
       cantorPrimitiveZeroAxiomValid_tag, cantorPrimitiveSuccessorAxiomValid_tag,
       cantorPrimitiveProjectionAxiomValid_tag, cantorPrimitiveCompositionAxiomValid_tag,
       cantorPrimitiveRecursionZeroAxiomValid_tag,
       cantorPrimitiveRecursionSuccessorAxiomValid_tag, cantorInductionAxiomValid_tag,
       cantorUniversalDistributeAxiomValid_tag,
       Formula.ofTree_toTree, Term.ofTree_toTree, TermArgs.ofTree_toTree,
       PRCode.ofTree_toTree, PRArgs.ofTree_toTree])

theorem lobGeneralAxiomLeaf_of_axiom (code : AxiomCode) :
    lobGeneralAxiomLeaf code.code = lobTheoremCode code.formula.code + 1 := by
  have valid : cantorAxiomValidCandidate (cantorTreeCode code.toTree) = true :=
    lobGeneralAxiomLeaf_candidate_complete code
  have converted : bitToCantorCode code.code = cantorTreeCode code.toTree :=
    bitToCantorCode_of_tree _
  have state : cantorAxiomState (cantorTreeCode code.toTree) =
      code.formula.cantorCode + 2 := by
    simp [cantorAxiomState, cantorTreeOf_code, AxiomCode.ofTree_toTree]
  have previous : code.formula.cantorCode + 2 - 1 =
      code.formula.cantorCode + 1 := by omega
  simp only [lobGeneralAxiomLeaf, converted, valid, ite_true, state,
    previous, lobConclusionToBit_formula, lobWriteTheoremCode_theorem]

theorem lobGeneralAxiomLeaf_sound (axiomCode : Nat)
    (accepted : lobGeneralAxiomLeaf axiomCode ≠ 0) :
    ∃ formula : Formula,
      lobGeneralAxiomLeaf axiomCode = lobTheoremCode formula.code + 1 ∧
        Provable formula := by
  let tree := cantorTreeOf (bitToCantorCode axiomCode)
  have converted : bitToCantorCode axiomCode = cantorTreeCode tree := by
    dsimp [tree]
    exact (cantorTreeCode_of _).symm
  by_cases valid : cantorAxiomValidCandidate (bitToCantorCode axiomCode) = true
  · cases decoded : AxiomCode.ofTree tree with
    | none =>
        have invalid : cantorAxiomState (bitToCantorCode axiomCode) = 0 := by
          rw [converted]
          simp [cantorAxiomState, cantorTreeOf_code, decoded]
        have zero : lobGeneralAxiomLeaf axiomCode = 0 := by
          simp [lobGeneralAxiomLeaf, valid, invalid,
            lobWriteTheoremCode, lobConclusionToBit]
        exact (accepted zero).elim
    | some code =>
        have state : cantorAxiomState (bitToCantorCode axiomCode) =
            code.formula.cantorCode + 2 := by
          rw [converted]
          simp [cantorAxiomState, cantorTreeOf_code, decoded]
        have previous : code.formula.cantorCode + 2 - 1 =
            code.formula.cantorCode + 1 := by omega
        refine ⟨code.formula, ?_, provable_axiom code⟩
        simp only [lobGeneralAxiomLeaf, valid, ite_true, state, previous,
          lobConclusionToBit_formula, lobWriteTheoremCode_theorem]
  · have zero : lobGeneralAxiomLeaf axiomCode = 0 := by
      simp [lobGeneralAxiomLeaf, valid]
    exact (accepted zero).elim

end Kafes.Aritmetik
