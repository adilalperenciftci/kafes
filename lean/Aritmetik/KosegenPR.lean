import Aritmetik.KompaktKod
import Aritmetik.KodDonusum
import Aritmetik.KosegenIc
import Aritmetik.PRDerleyici

namespace Kafes.Aritmetik

#guard Formula.decode 1 == none
#guard substitutedCode 1 == 0

example :
    (Formula.universal (.equal (.bound 0) (.bound 1))).instantiate
        (compactNumeral 2) =
      .universal (.equal (.bound 0) (compactNumeral 2)) := by
  simp only [Formula.instantiate, Formula.substitute, Term.substitute,
    underBinder, atZero, Term.shift, compactNumeral_substitute]

example :
    (Formula.equal (.bound 0) (.bound 1)).instantiate
        (compactNumeral 2) =
      .equal (compactNumeral 2) (.bound 0) := rfl

def compactNumeralBitCode (number : Nat) : Nat :=
  cantorToBitCode (cantorCompactCode number)

theorem compactNumeralBitCode_correct (number : Nat) :
    compactNumeralBitCode number = (compactNumeral number).code := by
  rw [compactNumeralBitCode, cantorCompactCode_correct]
  exact cantorToBitCode_of_tree
    (Kafes.Sayi.Coded.toTree (compactNumeral number))

theorem compactNumeralBitCode_primrec : Primrec compactNumeralBitCode :=
  (cantorToBitCode_primrec.comp cantorCompactCode_primrec).of_eq (fun _ => rfl)

theorem compactNumeral_code_primrec :
    Primrec (fun number : Nat => (compactNumeral number).code) :=
  compactNumeralBitCode_primrec.of_eq compactNumeralBitCode_correct

def boundTermCode (index : Nat) : Nat :=
  bitNodeCode 0 (bitLeafCode index)

theorem boundTermCode_correct (index : Nat) :
    boundTermCode index = (Term.bound index).code := rfl

theorem boundTermCode_primrec : Primrec boundTermCode := by
  have body : Primrec (fun index : Nat => bitLeafCode index) := bitLeafCode_primrec
  exact (bitNodeCode_primrec.comp (Primrec.const 0) body).of_eq (fun _ => rfl)

def equalFormulaCode (first second : Nat) : Nat :=
  bitNodeCode 0 (bitNodeCode first second)

theorem equalFormulaCode_correct (first second : Term) :
    equalFormulaCode first.code second.code =
      (Formula.equal first second).code := rfl

theorem equalFormulaCode_primrec : Primrec₂ equalFormulaCode := by
  have body : Primrec₂ (fun first second : Nat => bitNodeCode first second) :=
    bitNodeCode_primrec
  exact (bitNodeCode_primrec.comp₂ (Primrec₂.const 0) body).of_eq
    (fun _ _ => rfl)

def atomicInput (index : Nat) : Nat :=
  (Formula.equal (.bound 0) (compactNumeral index)).code

theorem atomicInput_oneParameter (index : Nat) :
    (Formula.equal (.bound 0) (compactNumeral index)).OneParameter := by
  intro first second same
  simpa only [Formula.substitute, Term.substitute,
    compactNumeral_substitute] using
    congrArg (fun term => Formula.equal term (compactNumeral index)) same

def atomicOutput (index : Nat) : Nat :=
  (Formula.equal (compactNumeral (atomicInput index))
    (compactNumeral index)).code

theorem atomicInput_code (index : Nat) :
    atomicInput index =
      equalFormulaCode (boundTermCode 0) (compactNumeralBitCode index) := by
  rw [atomicInput, boundTermCode_correct, compactNumeralBitCode_correct]
  exact (equalFormulaCode_correct _ _).symm

theorem atomicOutput_code (index : Nat) :
    atomicOutput index =
      equalFormulaCode (compactNumeralBitCode (atomicInput index))
        (compactNumeralBitCode index) := by
  rw [atomicOutput, compactNumeralBitCode_correct,
    compactNumeralBitCode_correct]
  exact (equalFormulaCode_correct _ _).symm

theorem atomicInput_primrec : Primrec atomicInput := by
  have body : Primrec (fun index : Nat =>
      equalFormulaCode (boundTermCode 0) (compactNumeralBitCode index)) :=
    equalFormulaCode_primrec.comp (Primrec.const _) compactNumeralBitCode_primrec
  exact body.of_eq (fun index => (atomicInput_code index).symm)

theorem atomicOutput_primrec : Primrec atomicOutput := by
  have body : Primrec (fun index : Nat =>
      equalFormulaCode (compactNumeralBitCode (atomicInput index))
        (compactNumeralBitCode index)) :=
    equalFormulaCode_primrec.comp
      (compactNumeralBitCode_primrec.comp atomicInput_primrec)
      compactNumeralBitCode_primrec
  exact body.of_eq (fun index => (atomicOutput_code index).symm)

theorem substitutedCode_atomicInput (index : Nat) :
    substitutedCode (atomicInput index) = atomicOutput index := by
  rw [atomicInput, substitutedCode_of_code]
  simp only [Formula.instantiate, Formula.substitute,
    Term.substitute, compactNumeral_substitute, atZero, atomicOutput,
    atomicInput]

theorem atomicSubstitution_primrec :
    Primrec (fun index : Nat => substitutedCode (atomicInput index)) :=
  atomicOutput_primrec.of_eq (fun index => (substitutedCode_atomicInput index).symm)

theorem atomicSubstitution_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ index, function.eval [index] = substitutedCode (atomicInput index) :=
  PRCode.from_primrec_unary atomicSubstitution_primrec

def rightChildCode (number : Nat) : Nat :=
  Kafes.Sayi.right (number / 2)

theorem rightChildCode_node (first second : Nat) :
    rightChildCode (bitNodeCode first second) = second := by
  have half : (2 * Kafes.Sayi.pair first second + 1) / 2 =
      Kafes.Sayi.pair first second := by omega
  simp only [rightChildCode, bitNodeCode, half,
    (Kafes.Sayi.unpair first second).2]

theorem rightChildCode_primrec : Primrec rightChildCode :=
  (sayi_right_primrec.comp
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2))).of_eq
    (fun _ => rfl)

def atomicCodeTransform (number : Nat) : Nat :=
  equalFormulaCode (compactNumeralBitCode number)
    (rightChildCode (rightChildCode number))

theorem atomicCodeTransform_primrec : Primrec atomicCodeTransform := by
  have second : Primrec (fun number : Nat =>
      rightChildCode (rightChildCode number)) :=
    rightChildCode_primrec.comp rightChildCode_primrec
  exact (equalFormulaCode_primrec.comp compactNumeralBitCode_primrec
    second).of_eq (fun _ => rfl)

theorem atomicCodeTransform_correct (index : Nat) :
    atomicCodeTransform (atomicInput index) =
      substitutedCode (atomicInput index) := by
  rw [substitutedCode_atomicInput, atomicCodeTransform,
    atomicOutput_code, atomicInput_code]
  simp only [equalFormulaCode, rightChildCode_node]

theorem atomicCodeTransform_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ index, function.eval [atomicInput index] =
        substitutedCode (atomicInput index) := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary atomicCodeTransform_primrec
  exact ⟨function, wellFormed, unary,
    fun index => (evaluates _).trans (atomicCodeTransform_correct index)⟩

theorem atomicCodeTransform_correct_closed (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    atomicCodeTransform (Formula.equal (.bound 0) term).code =
      substitutedCode (Formula.equal (.bound 0) term).code := by
  have inputCode : (Formula.equal (.bound 0) term).code =
      equalFormulaCode (boundTermCode 0) term.code := by
    rw [boundTermCode_correct]
    exact (equalFormulaCode_correct _ _).symm
  calc
    atomicCodeTransform (Formula.equal (.bound 0) term).code =
        equalFormulaCode
          (compactNumeralBitCode (Formula.equal (.bound 0) term).code)
          term.code := by
      rw [inputCode]
      simp only [atomicCodeTransform, equalFormulaCode, rightChildCode_node]
    _ = (Formula.equal (compactNumeral (Formula.equal (.bound 0) term).code)
        term).code := by
      rw [compactNumeralBitCode_correct, equalFormulaCode_correct]
    _ = substitutedCode (Formula.equal (.bound 0) term).code := by
      rw [substitutedCode_of_code]
      simp only [Formula.instantiate, Formula.substitute,
        Term.substitute, atZero, closed]

theorem atomicCodeTransform_closed_code (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      function.eval [(Formula.equal (.bound 0) term).code] =
        substitutedCode (Formula.equal (.bound 0) term).code := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary atomicCodeTransform_primrec
  exact ⟨function, wellFormed, unary,
    (evaluates _).trans (atomicCodeTransform_correct_closed term closed)⟩

def leftChildCode (number : Nat) : Nat :=
  Kafes.Sayi.left (number / 2)

theorem leftChildCode_node (first second : Nat) :
    leftChildCode (bitNodeCode first second) = first := by
  have half : (2 * Kafes.Sayi.pair first second + 1) / 2 =
      Kafes.Sayi.pair first second := by omega
  simp only [leftChildCode, bitNodeCode, half,
    (Kafes.Sayi.unpair first second).1]

theorem leftChildCode_primrec : Primrec leftChildCode :=
  (sayi_left_primrec.comp
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2))).of_eq
    (fun _ => rfl)

def callTermCode (functionCode argumentCode : Nat) : Nat :=
  bitNodeCode (bitLeafCode 4)
    (bitNodeCode functionCode (bitNodeCode argumentCode 0))

theorem callTermCode_correct (function : PRCode) (argument : Term) :
    callTermCode function.code argument.code =
      (Term.call function (.cons argument .nil)).code := rfl

theorem callTermCode_primrec : Primrec₂ callTermCode := by
  have arguments : Primrec₂ (fun (_ : Nat) (argumentCode : Nat) =>
      bitNodeCode argumentCode 0) :=
    bitNodeCode_primrec.comp₂ Primrec₂.right (Primrec₂.const 0)
  have body : Primrec₂ (fun (functionCode argumentCode : Nat) =>
      bitNodeCode functionCode (bitNodeCode argumentCode 0)) :=
    bitNodeCode_primrec.comp₂ Primrec₂.left arguments
  exact (bitNodeCode_primrec.comp₂
    (Primrec₂.const (bitLeafCode 4)) body).of_eq (fun _ _ => rfl)

def diagonalAtomicInput (function : PRCode) (term : Term) : Nat :=
  (Formula.equal (.call function (.cons (.bound 0) .nil)) term).code

theorem diagonalAtomicInput_code (function : PRCode) (term : Term) :
    diagonalAtomicInput function term =
      equalFormulaCode (callTermCode function.code (boundTermCode 0))
        term.code := by
  rw [boundTermCode_correct, callTermCode_correct,
    equalFormulaCode_correct]
  rfl

def diagonalAtomicFunctionCode (number : Nat) : Nat :=
  leftChildCode (rightChildCode (leftChildCode (rightChildCode number)))

theorem diagonalAtomicFunctionCode_input (function : PRCode) (term : Term) :
    diagonalAtomicFunctionCode (diagonalAtomicInput function term) =
      function.code := by
  rw [diagonalAtomicInput_code]
  simp only [diagonalAtomicFunctionCode, equalFormulaCode,
    callTermCode, rightChildCode_node, leftChildCode_node]

theorem diagonalAtomicFunctionCode_primrec :
    Primrec diagonalAtomicFunctionCode :=
  (leftChildCode_primrec.comp
    (rightChildCode_primrec.comp
      (leftChildCode_primrec.comp rightChildCode_primrec))).of_eq
    (fun _ => rfl)

theorem diagonalAtomicRightCode_input (function : PRCode) (term : Term) :
    rightChildCode (rightChildCode (diagonalAtomicInput function term)) =
      term.code := by
  rw [diagonalAtomicInput_code]
  simp only [equalFormulaCode, rightChildCode_node]

def diagonalAtomicTransform (number : Nat) : Nat :=
  equalFormulaCode
    (callTermCode (diagonalAtomicFunctionCode number)
      (compactNumeralBitCode number))
    (rightChildCode (rightChildCode number))

theorem diagonalAtomicTransform_primrec :
    Primrec diagonalAtomicTransform := by
  have call : Primrec (fun number : Nat =>
      callTermCode (diagonalAtomicFunctionCode number)
        (compactNumeralBitCode number)) :=
    callTermCode_primrec.comp diagonalAtomicFunctionCode_primrec
      compactNumeralBitCode_primrec
  have rightCode : Primrec (fun number : Nat =>
      rightChildCode (rightChildCode number)) :=
    rightChildCode_primrec.comp rightChildCode_primrec
  exact (equalFormulaCode_primrec.comp call rightCode).of_eq (fun _ => rfl)

theorem diagonalAtomicTransform_correct (function : PRCode) (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    diagonalAtomicTransform (diagonalAtomicInput function term) =
      substitutedCode (diagonalAtomicInput function term) := by
  calc
    diagonalAtomicTransform (diagonalAtomicInput function term) =
        equalFormulaCode
          (callTermCode function.code
            (compactNumeralBitCode (diagonalAtomicInput function term)))
          term.code := by
      simp only [diagonalAtomicTransform, diagonalAtomicFunctionCode_input,
        diagonalAtomicRightCode_input]
    _ = (Formula.equal (.call function (.cons
        (compactNumeral (diagonalAtomicInput function term)) .nil)) term).code := by
      rw [compactNumeralBitCode_correct, callTermCode_correct,
        equalFormulaCode_correct]
    _ = substitutedCode (diagonalAtomicInput function term) := by
      rw [diagonalAtomicInput, substitutedCode_of_code]
      simp only [Formula.instantiate, Formula.substitute, Term.substitute,
        TermArgs.substitute, atZero, closed]

theorem diagonalAtomicTransform_code :
    ∃ code : PRCode, code.WellFormed ∧ code.arity = 1 ∧
      ∀ function term, (∀ replacement : Nat → Term,
        term.substitute replacement = term) →
        code.eval [diagonalAtomicInput function term] =
          substitutedCode (diagonalAtomicInput function term) := by
  obtain ⟨code, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary diagonalAtomicTransform_primrec
  exact ⟨code, wellFormed, unary, fun function term closed =>
    (evaluates _).trans (diagonalAtomicTransform_correct function term closed)⟩

theorem fixedPoint_internal_local (function : PRCode)
    (wellFormed : function.WellFormed) (unary : function.arity = 1)
    (body : Formula) (onlyParameter : body.OneParameter)
    (representsAt : function.eval [(diagonalTemplate function body).code] =
      substitutedCode (diagonalTemplate function body).code) :
    Provable (.implies (fixedPoint function body)
      (body.instantiate (compactNumeral (fixedPoint function body).code))) ∧
    Provable (.implies
      (body.instantiate (compactNumeral (fixedPoint function body).code))
      (fixedPoint function body)) := by
  let input := (diagonalTemplate function body).code
  let sentence := fixedPoint function body
  let diagonalCall : Term :=
    .call function (.cons (compactNumeral input) .nil)
  have value : function.eval [input] = sentence.code := by
    change function.eval [input] = (fixedPoint function body).code
    rw [representsAt, substitutedCode_template]
  have computed : Provable (.equal
      (.call function (.cons (numeral input) .nil))
      (numeral sentence.code)) := by
    have numeric := PRCode.provable_numeric function wellFormed [input]
      (by simp only [List.length_cons, List.length_nil, unary])
    simpa only [TermArgs.numerals, List.map_cons, List.map_nil,
      TermArgs.fromList, value] using numeric
  have inputConverted : Provable (.equal diagonalCall
      (.call function (.cons (numeral input) .nil))) := by
    simpa only [diagonalCall, List.nil_append, TermArgs.fromList] using
      (provable_call_replace function [] [] (compactNumeral_provable input))
  have outputConverted : Provable (.equal (numeral sentence.code)
      (compactNumeral sentence.code)) :=
    provable_eq_symm (compactNumeral_provable sentence.code)
  have calculate : Provable (.equal diagonalCall
      (compactNumeral sentence.code)) :=
    provable_eq_trans (provable_eq_trans inputConverted computed)
      outputConverted
  have forward : Provable (.implies (body.instantiate diagonalCall)
      (body.instantiate (compactNumeral sentence.code))) :=
    provable_mp
      (provable_axiom (.equalitySubstitution body diagonalCall
        (compactNumeral sentence.code))) calculate
  have backward : Provable (.implies
      (body.instantiate (compactNumeral sentence.code))
      (body.instantiate diagonalCall)) :=
    provable_mp
      (provable_axiom (.equalitySubstitution body
        (compactNumeral sentence.code) diagonalCall))
      (provable_eq_symm calculate)
  have shape : sentence = body.instantiate diagonalCall :=
    fixedPoint_shape function body onlyParameter
  simpa only [← shape, sentence] using And.intro forward backward

def diagonalAtomicBody (term : Term) : Formula :=
  .equal (.bound 0) term

theorem diagonalAtomicBody_oneParameter (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    (diagonalAtomicBody term).OneParameter := by
  intro first second same
  simp only [diagonalAtomicBody, Formula.substitute,
    Term.substitute, closed]
  exact congrArg (fun value => Formula.equal value term) same

theorem diagonalAtomicBody_template (function : PRCode) (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    diagonalTemplate function (diagonalAtomicBody term) =
      .equal (.call function (.cons (.bound 0) .nil)) term := by
  simp only [diagonalTemplate, diagonalAtomicBody, Formula.instantiate,
    Formula.substitute, Term.substitute, atZero, closed]

theorem diagonalAtomic_internal_closed (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      (Provable (.implies (fixedPoint function (diagonalAtomicBody term))
        ((diagonalAtomicBody term).instantiate
          (compactNumeral (fixedPoint function (diagonalAtomicBody term)).code))) ∧
       Provable (.implies
        ((diagonalAtomicBody term).instantiate
          (compactNumeral (fixedPoint function (diagonalAtomicBody term)).code))
        (fixedPoint function (diagonalAtomicBody term)))) := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary diagonalAtomicTransform_primrec
  have templateCode :
      (diagonalTemplate function (diagonalAtomicBody term)).code =
        diagonalAtomicInput function term := by
    rw [diagonalAtomicBody_template function term closed]
    rfl
  have representsAt :
      function.eval
          [(diagonalTemplate function (diagonalAtomicBody term)).code] =
        substitutedCode
          (diagonalTemplate function (diagonalAtomicBody term)).code := by
    rw [templateCode]
    exact (evaluates _).trans
      (diagonalAtomicTransform_correct function term closed)
  exact ⟨function, wellFormed, unary,
    fixedPoint_internal_local function wellFormed unary
      (diagonalAtomicBody term)
      (diagonalAtomicBody_oneParameter term closed) representsAt⟩

#print axioms diagonalAtomicTransform_code
#print axioms fixedPoint_internal_local
#print axioms diagonalAtomic_internal_closed

def addTermCode (first second : Nat) : Nat :=
  bitNodeCode (bitLeafCode 2) (bitNodeCode first second)

theorem addTermCode_correct (first second : Term) :
    addTermCode first.code second.code = (Term.add first second).code := rfl

theorem addTermCode_primrec : Primrec₂ addTermCode := by
  exact (bitNodeCode_primrec.comp₂ (Primrec₂.const (bitLeafCode 2))
    bitNodeCode_primrec).of_eq (fun _ _ => rfl)

def universalFormulaCode (body : Nat) : Nat :=
  bitNodeCode (bitLeafCode 2) body

theorem universalFormulaCode_correct (body : Formula) :
    universalFormulaCode body.code = (Formula.universal body).code := rfl

theorem universalFormulaCode_primrec : Primrec universalFormulaCode :=
  (bitNodeCode_primrec.comp
    (Primrec.const (bitLeafCode 2)) Primrec.id).of_eq (fun _ => rfl)

def binderInput (index : Nat) : Nat :=
  (Formula.universal (.equal (.bound 0)
    (.add (.bound 1) (compactNumeral index)))).code

theorem binderInput_oneParameter (index : Nat) :
    (Formula.universal (.equal (.bound 0)
      (.add (.bound 1) (compactNumeral index)))).OneParameter := by
  intro first second same
  have lifted : underBinder first 1 = underBinder second 1 :=
    congrArg Term.shift same
  simp only [Formula.substitute, Term.substitute,
    compactNumeral_substitute, underBinder]
  change (first 0).shift = (second 0).shift at lifted
  rw [lifted]

def binderOutput (index : Nat) : Nat :=
  (Formula.universal (.equal (.bound 0)
    (.add (compactNumeral (binderInput index)) (compactNumeral index)))).code

theorem binderInput_code (index : Nat) :
    binderInput index =
      universalFormulaCode
        (equalFormulaCode (boundTermCode 0)
          (addTermCode (boundTermCode 1) (compactNumeralBitCode index))) := by
  simp only [binderInput, universalFormulaCode_correct,
    equalFormulaCode_correct, addTermCode_correct,
    boundTermCode_correct, compactNumeralBitCode_correct]

theorem binderOutput_code (index : Nat) :
    binderOutput index =
      universalFormulaCode
        (equalFormulaCode (boundTermCode 0)
          (addTermCode (compactNumeralBitCode (binderInput index))
            (compactNumeralBitCode index))) := by
  simp only [binderOutput, universalFormulaCode_correct,
    equalFormulaCode_correct, addTermCode_correct,
    boundTermCode_correct, compactNumeralBitCode_correct]

theorem binderInput_primrec : Primrec binderInput := by
  have added : Primrec (fun index : Nat =>
      addTermCode (boundTermCode 1) (compactNumeralBitCode index)) :=
    addTermCode_primrec.comp (Primrec.const _) compactNumeralBitCode_primrec
  have equated : Primrec (fun index : Nat =>
      equalFormulaCode (boundTermCode 0)
        (addTermCode (boundTermCode 1) (compactNumeralBitCode index))) :=
    equalFormulaCode_primrec.comp (Primrec.const _) added
  exact (universalFormulaCode_primrec.comp equated).of_eq
    (fun index => (binderInput_code index).symm)

theorem binderOutput_primrec : Primrec binderOutput := by
  have added : Primrec (fun index : Nat =>
      addTermCode (compactNumeralBitCode (binderInput index))
        (compactNumeralBitCode index)) :=
    addTermCode_primrec.comp
      (compactNumeralBitCode_primrec.comp binderInput_primrec)
      compactNumeralBitCode_primrec
  have equated : Primrec (fun index : Nat =>
      equalFormulaCode (boundTermCode 0)
        (addTermCode (compactNumeralBitCode (binderInput index))
          (compactNumeralBitCode index))) :=
    equalFormulaCode_primrec.comp (Primrec.const _) added
  exact (universalFormulaCode_primrec.comp equated).of_eq
    (fun index => (binderOutput_code index).symm)

theorem substitutedCode_binderInput (index : Nat) :
    substitutedCode (binderInput index) = binderOutput index := by
  rw [binderInput, substitutedCode_of_code]
  simp only [Formula.instantiate, Formula.substitute, Term.substitute,
    underBinder, atZero, Term.shift, compactNumeral_substitute,
    binderOutput, binderInput]

theorem binderSubstitution_primrec :
    Primrec (fun index : Nat => substitutedCode (binderInput index)) :=
  binderOutput_primrec.of_eq (fun index => (substitutedCode_binderInput index).symm)

theorem binderSubstitution_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ index, function.eval [index] = substitutedCode (binderInput index) :=
  PRCode.from_primrec_unary binderSubstitution_primrec

def binderSecondTermCode (number : Nat) : Nat :=
  rightChildCode (rightChildCode (rightChildCode
    (rightChildCode (rightChildCode number))))

theorem binderSecondTermCode_correct (index : Nat) :
    binderSecondTermCode (binderInput index) =
      compactNumeralBitCode index := by
  rw [binderSecondTermCode, binderInput_code]
  simp only [universalFormulaCode, equalFormulaCode, addTermCode,
    rightChildCode_node]

theorem binderSecondTermCode_primrec : Primrec binderSecondTermCode := by
  exact (rightChildCode_primrec.comp
    (rightChildCode_primrec.comp
      (rightChildCode_primrec.comp
        (rightChildCode_primrec.comp rightChildCode_primrec)))).of_eq
    (fun _ => rfl)

def binderCodeTransform (number : Nat) : Nat :=
  universalFormulaCode (equalFormulaCode (boundTermCode 0)
    (addTermCode (compactNumeralBitCode number)
      (binderSecondTermCode number)))

theorem binderCodeTransform_primrec : Primrec binderCodeTransform := by
  have added : Primrec (fun number : Nat =>
      addTermCode (compactNumeralBitCode number)
        (binderSecondTermCode number)) :=
    addTermCode_primrec.comp compactNumeralBitCode_primrec
      binderSecondTermCode_primrec
  have equated : Primrec (fun number : Nat =>
      equalFormulaCode (boundTermCode 0)
        (addTermCode (compactNumeralBitCode number)
          (binderSecondTermCode number))) :=
    equalFormulaCode_primrec.comp (Primrec.const _) added
  exact (universalFormulaCode_primrec.comp equated).of_eq (fun _ => rfl)

theorem binderCodeTransform_correct (index : Nat) :
    binderCodeTransform (binderInput index) =
      substitutedCode (binderInput index) := by
  rw [substitutedCode_binderInput, binderCodeTransform,
    binderOutput_code, binderSecondTermCode_correct]

theorem binderCodeTransform_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ index, function.eval [binderInput index] =
        substitutedCode (binderInput index) := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary binderCodeTransform_primrec
  exact ⟨function, wellFormed, unary,
    fun index => (evaluates _).trans (binderCodeTransform_correct index)⟩

def universalNest (depth : Nat) (body : Formula) : Formula :=
  depth.rec body (fun _ previous => .universal previous)

def liftSubst : Nat → (Nat → Term) → Nat → Term
  | 0, replacement => replacement
  | depth + 1, replacement => underBinder (liftSubst depth replacement)

theorem liftSubst_underBinder (depth : Nat) (replacement : Nat → Term) :
    liftSubst depth (underBinder replacement) =
      underBinder (liftSubst depth replacement) := by
  induction depth with
  | zero => rfl
  | succ depth hypothesis =>
      change underBinder (liftSubst depth (underBinder replacement)) =
        underBinder (underBinder (liftSubst depth replacement))
      rw [hypothesis]

theorem universalNest_substitute (depth : Nat) (body : Formula)
    (replacement : Nat → Term) :
    (universalNest depth body).substitute replacement =
      universalNest depth (body.substitute (liftSubst depth replacement)) := by
  induction depth generalizing replacement with
  | zero => rfl
  | succ depth hypothesis =>
      change Formula.universal ((universalNest depth body).substitute
          (underBinder replacement)) =
        Formula.universal (universalNest depth
          (body.substitute (liftSubst (depth + 1) replacement)))
      rw [hypothesis (underBinder replacement),
        liftSubst_underBinder]
      rfl

theorem liftSubst_compact_target (depth number : Nat) :
    liftSubst depth (atZero (compactNumeral number)) depth =
      compactNumeral number := by
  induction depth with
  | zero => rfl
  | succ depth hypothesis =>
      change (liftSubst depth (atZero (compactNumeral number)) depth).shift =
        compactNumeral number
      rw [hypothesis, Term.shift, compactNumeral_substitute]

def universalNestCode (depth bodyCode : Nat) : Nat :=
  depth.rec bodyCode (fun _ previous => universalFormulaCode previous)

theorem universalNestCode_correct (depth : Nat) (body : Formula) :
    universalNestCode depth body.code = (universalNest depth body).code := by
  induction depth with
  | zero => rfl
  | succ depth hypothesis =>
      change universalFormulaCode (universalNestCode depth body.code) =
        (Formula.universal (universalNest depth body)).code
      rw [hypothesis, universalFormulaCode_correct]

theorem universalNestCode_primrec : Primrec₂ universalNestCode := by
  have step : Primrec₂ (fun (_ : Nat) (state : Nat × Nat) =>
      universalFormulaCode state.2) :=
    universalFormulaCode_primrec.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
  exact (Primrec.nat_rec Primrec.id step).swap.of_eq (fun _ _ => rfl)

def nestedInput (depth : Nat) : Nat :=
  (universalNest depth (.equal (.bound depth) .zero)).code

def nestedOutput (depth : Nat) : Nat :=
  (universalNest depth (.equal (compactNumeral (nestedInput depth)) .zero)).code

theorem nestedInput_code (depth : Nat) :
    nestedInput depth =
      universalNestCode depth (equalFormulaCode (boundTermCode depth) 0) := by
  rw [boundTermCode_correct]
  change (universalNest depth (.equal (.bound depth) .zero)).code =
    universalNestCode depth
      (equalFormulaCode (Term.bound depth).code (Term.zero).code)
  rw [equalFormulaCode_correct, universalNestCode_correct]

theorem nestedOutput_code (depth : Nat) :
    nestedOutput depth =
      universalNestCode depth
        (equalFormulaCode (compactNumeralBitCode (nestedInput depth)) 0) := by
  rw [compactNumeralBitCode_correct]
  change (universalNest depth
    (.equal (compactNumeral (nestedInput depth)) .zero)).code =
      universalNestCode depth
        (equalFormulaCode (compactNumeral (nestedInput depth)).code
          (Term.zero).code)
  rw [equalFormulaCode_correct, universalNestCode_correct]

theorem nestedInput_primrec : Primrec nestedInput := by
  have body : Primrec (fun depth : Nat =>
      equalFormulaCode (boundTermCode depth) 0) :=
    equalFormulaCode_primrec.comp boundTermCode_primrec (Primrec.const 0)
  exact (universalNestCode_primrec.comp Primrec.id body).of_eq
    (fun depth => (nestedInput_code depth).symm)

theorem nestedOutput_primrec : Primrec nestedOutput := by
  have body : Primrec (fun depth : Nat =>
      equalFormulaCode (compactNumeralBitCode (nestedInput depth)) 0) :=
    equalFormulaCode_primrec.comp
      (compactNumeralBitCode_primrec.comp nestedInput_primrec)
      (Primrec.const 0)
  exact (universalNestCode_primrec.comp Primrec.id body).of_eq
    (fun depth => (nestedOutput_code depth).symm)

theorem substitutedCode_nestedInput (depth : Nat) :
    substitutedCode (nestedInput depth) = nestedOutput depth := by
  rw [nestedInput, substitutedCode_of_code]
  simp only [Formula.instantiate, universalNest_substitute,
    Formula.substitute, Term.substitute, liftSubst_compact_target,
    nestedOutput, nestedInput]

theorem nestedSubstitution_primrec :
    Primrec (fun depth : Nat => substitutedCode (nestedInput depth)) :=
  nestedOutput_primrec.of_eq (fun depth => (substitutedCode_nestedInput depth).symm)

theorem nestedSubstitution_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ depth, function.eval [depth] = substitutedCode (nestedInput depth) :=
  PRCode.from_primrec_unary nestedSubstitution_primrec

def peelUniversal (state : Nat × Nat) : Nat × Nat :=
  if state.1 % 2 = 1 then
    if Kafes.Sayi.left (state.1 / 2) = bitLeafCode 2 then
      (rightChildCode state.1, state.2 + 1)
    else state
  else state

theorem peelUniversal_primrec : Primrec peelUniversal := by
  have current : Primrec (fun state : Nat × Nat => state.1) := Primrec.fst
  have count : Primrec (fun state : Nat × Nat => state.2) := Primrec.snd
  have half : Primrec (fun state : Nat × Nat => state.1 / 2) :=
    Primrec.nat_div.comp current (Primrec.const 2)
  have odd : PrimrecPred (fun state : Nat × Nat => state.1 % 2 = 1) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp current (Primrec.const 2))
      (Primrec.const 1)
  have tag : PrimrecPred (fun state : Nat × Nat =>
      Kafes.Sayi.left (state.1 / 2) = bitLeafCode 2) :=
    Primrec.eq.comp (sayi_left_primrec.comp half)
      (Primrec.const (bitLeafCode 2))
  have next : Primrec (fun state : Nat × Nat =>
      (rightChildCode state.1, state.2 + 1)) :=
    Primrec.pair (rightChildCode_primrec.comp current)
      (Primrec.succ.comp count)
  exact (Primrec.ite odd (Primrec.ite tag next Primrec.id)
    Primrec.id).of_eq (fun _ => rfl)

def peelIter (fuel : Nat) (state : Nat × Nat) : Nat × Nat :=
  fuel.rec state (fun _ previous => peelUniversal previous)

def peelPrefix (number : Nat) : Nat :=
  (peelIter number (number, 0)).2

def peelCore (number : Nat) : Nat :=
  (peelIter number (number, 0)).1

theorem peelPrefix_primrec : Primrec peelPrefix := by
  have initial : Primrec (fun number : Nat => (number, 0)) :=
    Primrec.pair Primrec.id (Primrec.const 0)
  have step : Primrec₂ (fun (_ : Nat) (indexed : Nat × (Nat × Nat)) =>
      peelUniversal indexed.2) :=
    peelUniversal_primrec.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
  have iterations : Primrec (fun number : Nat =>
      peelIter number (number, 0)) :=
    (Primrec.nat_rec' Primrec.id initial step).of_eq (fun _ => rfl)
  exact (Primrec.snd.comp iterations).of_eq (fun _ => rfl)

theorem peelCore_primrec : Primrec peelCore := by
  have initial : Primrec (fun number : Nat => (number, 0)) :=
    Primrec.pair Primrec.id (Primrec.const 0)
  have step : Primrec₂ (fun (_ : Nat) (indexed : Nat × (Nat × Nat)) =>
      peelUniversal indexed.2) :=
    peelUniversal_primrec.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
  have iterations : Primrec (fun number : Nat =>
      peelIter number (number, 0)) :=
    (Primrec.nat_rec' Primrec.id initial step).of_eq (fun _ => rfl)
  exact (Primrec.fst.comp iterations).of_eq (fun _ => rfl)

def nestedCodeTransform (number : Nat) : Nat :=
  universalNestCode (peelPrefix number)
    (equalFormulaCode (compactNumeralBitCode number) 0)

theorem nestedCodeTransform_primrec : Primrec nestedCodeTransform := by
  have body : Primrec (fun number : Nat =>
      equalFormulaCode (compactNumeralBitCode number) 0) :=
    equalFormulaCode_primrec.comp compactNumeralBitCode_primrec
      (Primrec.const 0)
  exact (universalNestCode_primrec.comp peelPrefix_primrec body).of_eq
    (fun _ => rfl)

theorem peelUniversal_universal (bodyCode count : Nat) :
    peelUniversal (universalFormulaCode bodyCode, count) =
      (bodyCode, count + 1) := by
  have odd : universalFormulaCode bodyCode % 2 = 1 := by
    unfold universalFormulaCode bitNodeCode
    omega
  have half : universalFormulaCode bodyCode / 2 =
      Kafes.Sayi.pair (bitLeafCode 2) bodyCode := by
    unfold universalFormulaCode bitNodeCode
    omega
  have tag : Kafes.Sayi.left (universalFormulaCode bodyCode / 2) =
      bitLeafCode 2 := by
    rw [half]
    exact (Kafes.Sayi.unpair _ _).1
  rw [peelUniversal, ite_eq_left odd, ite_eq_left tag]
  simp only [universalFormulaCode, rightChildCode_node]

theorem peelUniversal_equal (first second count : Nat) :
    peelUniversal (equalFormulaCode first second, count) =
      (equalFormulaCode first second, count) := by
  have half : equalFormulaCode first second / 2 =
      Kafes.Sayi.pair 0 (bitNodeCode first second) := by
    unfold equalFormulaCode bitNodeCode
    omega
  have tag : Kafes.Sayi.left (equalFormulaCode first second / 2) = 0 := by
    rw [half]
    exact (Kafes.Sayi.unpair _ _).1
  have different : Kafes.Sayi.left (equalFormulaCode first second / 2) ≠
      bitLeafCode 2 := by
    rw [tag]
    decide
  by_cases odd : equalFormulaCode first second % 2 = 1
  · simp only [peelUniversal, ite_eq_left odd, ite_eq_right different]
  · simp only [peelUniversal, ite_eq_right odd]

theorem peelIter_add (first second : Nat) (state : Nat × Nat) :
    peelIter (first + second) state =
      peelIter second (peelIter first state) := by
  induction second with
  | zero => simp only [Nat.add_zero, peelIter, Nat.rec_zero]
  | succ second hypothesis =>
      change peelUniversal (peelIter (first + second) state) =
        peelUniversal (peelIter second (peelIter first state))
      rw [hypothesis]

theorem peelIter_universal_prefix (fuel remaining bodyCode count : Nat) :
    peelIter fuel (universalNestCode (fuel + remaining) bodyCode, count) =
      (universalNestCode remaining bodyCode, count + fuel) := by
  induction fuel generalizing remaining count with
  | zero => simp only [Nat.zero_add, Nat.add_zero, peelIter, Nat.rec_zero]
  | succ fuel hypothesis =>
      change peelUniversal
        (peelIter fuel
          (universalNestCode (fuel + 1 + remaining) bodyCode, count)) =
        (universalNestCode remaining bodyCode, count + (fuel + 1))
      have rearrange : fuel + 1 + remaining = fuel + (remaining + 1) := by
        omega
      rw [rearrange, hypothesis (remaining + 1) count]
      change peelUniversal
        (universalFormulaCode (universalNestCode remaining bodyCode),
          count + fuel) =
        (universalNestCode remaining bodyCode, count + (fuel + 1))
      rw [peelUniversal_universal]
      simp only [Nat.add_succ]

theorem peelIter_equal_stable (fuel first second count : Nat) :
    peelIter fuel (equalFormulaCode first second, count) =
      (equalFormulaCode first second, count) := by
  induction fuel with
  | zero => rfl
  | succ fuel hypothesis =>
      change peelUniversal
        (peelIter fuel (equalFormulaCode first second, count)) = _
      rw [hypothesis, peelUniversal_equal]

theorem universalFormulaCode_gt (bodyCode : Nat) :
    bodyCode < universalFormulaCode bodyCode := by
  have bound : bodyCode ≤ Kafes.Sayi.pair (bitLeafCode 2) bodyCode := by
    have rightLe := Kafes.Sayi.right_le
      (Kafes.Sayi.pair (bitLeafCode 2) bodyCode)
    rw [(Kafes.Sayi.unpair _ _).2] at rightLe
    exact rightLe
  unfold universalFormulaCode bitNodeCode
  omega

theorem universalNestCode_ge (depth bodyCode : Nat) :
    depth ≤ universalNestCode depth bodyCode := by
  induction depth with
  | zero => omega
  | succ depth hypothesis =>
      change depth + 1 ≤
        universalFormulaCode (universalNestCode depth bodyCode)
      have grows := universalFormulaCode_gt
        (universalNestCode depth bodyCode)
      omega

theorem peelIter_universal_equal (depth first second : Nat) :
    peelIter (universalNestCode depth (equalFormulaCode first second))
        (universalNestCode depth (equalFormulaCode first second), 0) =
      (equalFormulaCode first second, depth) := by
  let core := equalFormulaCode first second
  let input := universalNestCode depth core
  have lower : depth ≤ input := universalNestCode_ge depth core
  have decompose : input = depth + (input - depth) := by omega
  have peeled : peelIter depth (input, 0) = (core, depth) := by
    simpa only [input, core, Nat.add_zero, Nat.zero_add,
      universalNestCode, Nat.rec_zero] using
      peelIter_universal_prefix depth 0 core 0
  have stable : peelIter (input - depth) (core, depth) =
      (core, depth) :=
    peelIter_equal_stable (input - depth) first second depth
  calc
    peelIter input (input, 0) =
        peelIter (input - depth) (peelIter depth (input, 0)) := by
      have combined := peelIter_add depth (input - depth) (input, 0)
      rw [← decompose] at combined
      exact combined
    _ = (core, depth) := by rw [peeled, stable]

theorem peelPrefix_universal_equal (depth first second : Nat) :
    peelPrefix (universalNestCode depth (equalFormulaCode first second)) =
      depth :=
  congrArg Prod.snd (peelIter_universal_equal depth first second)

theorem peelCore_universal_equal (depth first second : Nat) :
    peelCore (universalNestCode depth (equalFormulaCode first second)) =
      equalFormulaCode first second :=
  congrArg Prod.fst (peelIter_universal_equal depth first second)

theorem peelPrefix_nestedInput (depth : Nat) :
    peelPrefix (nestedInput depth) = depth := by
  rw [nestedInput_code, peelPrefix_universal_equal]

theorem liftSubst_target_eq (depth : Nat) (first second : Nat → Term)
    (same : first 0 = second 0) :
    liftSubst depth first depth = liftSubst depth second depth := by
  induction depth with
  | zero => exact same
  | succ depth hypothesis =>
      change (liftSubst depth first depth).shift =
        (liftSubst depth second depth).shift
      exact congrArg Term.shift hypothesis

theorem nestedInput_oneParameter (depth : Nat) :
    (universalNest depth (.equal (.bound depth) .zero)).OneParameter := by
  intro first second same
  simp only [universalNest_substitute, Formula.substitute, Term.substitute]
  rw [liftSubst_target_eq depth first second same]

theorem nestedCodeTransform_correct (depth : Nat) :
    nestedCodeTransform (nestedInput depth) =
      substitutedCode (nestedInput depth) := by
  rw [substitutedCode_nestedInput, nestedCodeTransform,
    peelPrefix_nestedInput, nestedOutput_code]

theorem nestedCodeTransform_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ depth, function.eval [nestedInput depth] =
        substitutedCode (nestedInput depth) := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary nestedCodeTransform_primrec
  exact ⟨function, wellFormed, unary,
    fun depth => (evaluates _).trans (nestedCodeTransform_correct depth)⟩

def nestedClosedInput (depth : Nat) (term : Term) : Nat :=
  (universalNest depth (.equal (.bound depth) term)).code

theorem nestedClosedInput_code (depth : Nat) (term : Term) :
    nestedClosedInput depth term =
      universalNestCode depth
        (equalFormulaCode (boundTermCode depth) term.code) := by
  rw [boundTermCode_correct, equalFormulaCode_correct,
    universalNestCode_correct]
  rfl

theorem peelPrefix_nestedClosedInput (depth : Nat) (term : Term) :
    peelPrefix (nestedClosedInput depth term) = depth := by
  rw [nestedClosedInput_code, peelPrefix_universal_equal]

theorem peelCore_nestedClosedInput (depth : Nat) (term : Term) :
    rightChildCode (rightChildCode
      (peelCore (nestedClosedInput depth term))) = term.code := by
  rw [nestedClosedInput_code, peelCore_universal_equal]
  simp only [equalFormulaCode, rightChildCode_node]

def nestedClosedTransform (number : Nat) : Nat :=
  universalNestCode (peelPrefix number)
    (equalFormulaCode (compactNumeralBitCode number)
      (rightChildCode (rightChildCode (peelCore number))))

theorem nestedClosedTransform_primrec : Primrec nestedClosedTransform := by
  have second : Primrec (fun number : Nat =>
      rightChildCode (rightChildCode (peelCore number))) :=
    rightChildCode_primrec.comp
      (rightChildCode_primrec.comp peelCore_primrec)
  have body : Primrec (fun number : Nat =>
      equalFormulaCode (compactNumeralBitCode number)
        (rightChildCode (rightChildCode (peelCore number)))) :=
    equalFormulaCode_primrec.comp compactNumeralBitCode_primrec second
  exact (universalNestCode_primrec.comp peelPrefix_primrec body).of_eq
    (fun _ => rfl)

theorem substitutedCode_nestedClosedInput (depth : Nat) (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    substitutedCode (nestedClosedInput depth term) =
      (universalNest depth
        (.equal (compactNumeral (nestedClosedInput depth term)) term)).code := by
  rw [nestedClosedInput, substitutedCode_of_code]
  simp only [Formula.instantiate, universalNest_substitute,
    Formula.substitute, Term.substitute, liftSubst_compact_target, closed]

theorem nestedClosedTransform_correct (depth : Nat) (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    nestedClosedTransform (nestedClosedInput depth term) =
      substitutedCode (nestedClosedInput depth term) := by
  calc
    nestedClosedTransform (nestedClosedInput depth term) =
        universalNestCode depth
          (equalFormulaCode
            (compactNumeralBitCode (nestedClosedInput depth term))
            term.code) := by
      simp only [nestedClosedTransform, peelPrefix_nestedClosedInput,
        peelCore_nestedClosedInput]
    _ = (universalNest depth (.equal
        (compactNumeral (nestedClosedInput depth term)) term)).code := by
      rw [compactNumeralBitCode_correct, equalFormulaCode_correct,
        universalNestCode_correct]
    _ = substitutedCode (nestedClosedInput depth term) :=
      (substitutedCode_nestedClosedInput depth term closed).symm

theorem nestedClosedTransform_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ depth term, (∀ replacement : Nat → Term,
        term.substitute replacement = term) →
        function.eval [nestedClosedInput depth term] =
          substitutedCode (nestedClosedInput depth term) := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary nestedClosedTransform_primrec
  exact ⟨function, wellFormed, unary, fun depth term closed =>
    (evaluates _).trans (nestedClosedTransform_correct depth term closed)⟩

theorem liftSubst_call_bound (depth : Nat) (function : PRCode) :
    liftSubst depth (atZero
      (.call function (.cons (.bound 0) .nil))) depth =
        .call function (.cons (.bound depth) .nil) := by
  induction depth with
  | zero => rfl
  | succ depth hypothesis =>
      change (liftSubst depth (atZero
        (.call function (.cons (.bound 0) .nil))) depth).shift = _
      rw [hypothesis]
      simp only [Term.shift, Term.substitute, TermArgs.substitute]

def nestedDiagonalInput (depth : Nat) (function : PRCode)
    (term : Term) : Nat :=
  (universalNest depth (.equal
    (.call function (.cons (.bound depth) .nil)) term)).code

theorem nestedDiagonalInput_code (depth : Nat) (function : PRCode)
    (term : Term) :
    nestedDiagonalInput depth function term =
      universalNestCode depth (equalFormulaCode
        (callTermCode function.code (boundTermCode depth)) term.code) := by
  rw [boundTermCode_correct, callTermCode_correct,
    equalFormulaCode_correct, universalNestCode_correct]
  rfl

theorem nestedDiagonalTemplate_eq (depth : Nat) (function : PRCode)
    (term : Term) (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    diagonalTemplate function
      (universalNest depth (.equal (.bound depth) term)) =
        universalNest depth (.equal
          (.call function (.cons (.bound depth) .nil)) term) := by
  simp only [diagonalTemplate, Formula.instantiate,
    universalNest_substitute, Formula.substitute, Term.substitute,
    liftSubst_call_bound, closed]

theorem peelPrefix_nestedDiagonalInput (depth : Nat)
    (function : PRCode) (term : Term) :
    peelPrefix (nestedDiagonalInput depth function term) = depth := by
  rw [nestedDiagonalInput_code, peelPrefix_universal_equal]

theorem peelCore_nestedDiagonalInput (depth : Nat)
    (function : PRCode) (term : Term) :
    diagonalAtomicFunctionCode (peelCore
      (nestedDiagonalInput depth function term)) = function.code := by
  rw [nestedDiagonalInput_code, peelCore_universal_equal]
  simp only [diagonalAtomicFunctionCode, equalFormulaCode,
    callTermCode, rightChildCode_node, leftChildCode_node]

theorem peelRight_nestedDiagonalInput (depth : Nat)
    (function : PRCode) (term : Term) :
    rightChildCode (rightChildCode (peelCore
      (nestedDiagonalInput depth function term))) = term.code := by
  rw [nestedDiagonalInput_code, peelCore_universal_equal]
  simp only [equalFormulaCode, rightChildCode_node]

def nestedDiagonalTransform (number : Nat) : Nat :=
  universalNestCode (peelPrefix number)
    (equalFormulaCode
      (callTermCode (diagonalAtomicFunctionCode (peelCore number))
        (compactNumeralBitCode number))
      (rightChildCode (rightChildCode (peelCore number))))

theorem nestedDiagonalTransform_primrec :
    Primrec nestedDiagonalTransform := by
  have functionCode : Primrec (fun number : Nat =>
      diagonalAtomicFunctionCode (peelCore number)) :=
    diagonalAtomicFunctionCode_primrec.comp peelCore_primrec
  have rightCode : Primrec (fun number : Nat =>
      rightChildCode (rightChildCode (peelCore number))) :=
    rightChildCode_primrec.comp
      (rightChildCode_primrec.comp peelCore_primrec)
  have call : Primrec (fun number : Nat =>
      callTermCode (diagonalAtomicFunctionCode (peelCore number))
        (compactNumeralBitCode number)) :=
    callTermCode_primrec.comp functionCode compactNumeralBitCode_primrec
  have body : Primrec (fun number : Nat =>
      equalFormulaCode
        (callTermCode (diagonalAtomicFunctionCode (peelCore number))
          (compactNumeralBitCode number))
        (rightChildCode (rightChildCode (peelCore number)))) :=
    equalFormulaCode_primrec.comp call rightCode
  exact (universalNestCode_primrec.comp peelPrefix_primrec body).of_eq
    (fun _ => rfl)

theorem substitutedCode_nestedDiagonalInput (depth : Nat)
    (function : PRCode) (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    substitutedCode (nestedDiagonalInput depth function term) =
      (universalNest depth (.equal
        (.call function (.cons
          (compactNumeral (nestedDiagonalInput depth function term)) .nil))
        term)).code := by
  rw [nestedDiagonalInput, substitutedCode_of_code]
  simp only [Formula.instantiate, universalNest_substitute,
    Formula.substitute, Term.substitute, TermArgs.substitute,
    liftSubst_compact_target, closed]

theorem nestedDiagonalTransform_correct (depth : Nat)
    (function : PRCode) (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    nestedDiagonalTransform (nestedDiagonalInput depth function term) =
      substitutedCode (nestedDiagonalInput depth function term) := by
  calc
    nestedDiagonalTransform (nestedDiagonalInput depth function term) =
        universalNestCode depth (equalFormulaCode
          (callTermCode function.code
            (compactNumeralBitCode (nestedDiagonalInput depth function term)))
          term.code) := by
      simp only [nestedDiagonalTransform, peelPrefix_nestedDiagonalInput,
        peelCore_nestedDiagonalInput, peelRight_nestedDiagonalInput]
    _ = (universalNest depth (.equal
        (.call function (.cons
          (compactNumeral (nestedDiagonalInput depth function term)) .nil))
        term)).code := by
      rw [compactNumeralBitCode_correct, callTermCode_correct,
        equalFormulaCode_correct, universalNestCode_correct]
    _ = substitutedCode (nestedDiagonalInput depth function term) :=
      (substitutedCode_nestedDiagonalInput depth function term closed).symm

theorem nestedDiagonalTransform_code :
    ∃ code : PRCode, code.WellFormed ∧ code.arity = 1 ∧
      ∀ depth function term, (∀ replacement : Nat → Term,
        term.substitute replacement = term) →
        code.eval [nestedDiagonalInput depth function term] =
          substitutedCode (nestedDiagonalInput depth function term) := by
  obtain ⟨code, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary nestedDiagonalTransform_primrec
  exact ⟨code, wellFormed, unary, fun depth function term closed =>
    (evaluates _).trans
      (nestedDiagonalTransform_correct depth function term closed)⟩

theorem nestedClosedInput_oneParameter (depth : Nat) (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    (universalNest depth (.equal (.bound depth) term)).OneParameter := by
  intro first second same
  simp only [universalNest_substitute, Formula.substitute,
    Term.substitute, closed]
  rw [liftSubst_target_eq depth first second same]

def nestedDiagonalBody (depth : Nat) (term : Term) : Formula :=
  universalNest depth (.equal (.bound depth) term)

theorem nestedDiagonal_internal_closed (depth : Nat) (term : Term)
    (closed : ∀ replacement : Nat → Term,
      term.substitute replacement = term) :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      (Provable (.implies (fixedPoint function (nestedDiagonalBody depth term))
        ((nestedDiagonalBody depth term).instantiate
          (compactNumeral
            (fixedPoint function (nestedDiagonalBody depth term)).code))) ∧
       Provable (.implies
        ((nestedDiagonalBody depth term).instantiate
          (compactNumeral
            (fixedPoint function (nestedDiagonalBody depth term)).code))
        (fixedPoint function (nestedDiagonalBody depth term)))) := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary nestedDiagonalTransform_primrec
  have templateCode :
      (diagonalTemplate function (nestedDiagonalBody depth term)).code =
        nestedDiagonalInput depth function term := by
    change (diagonalTemplate function
        (universalNest depth (.equal (.bound depth) term))).code =
      (universalNest depth (.equal
        (.call function (.cons (.bound depth) .nil)) term)).code
    rw [nestedDiagonalTemplate_eq depth function term closed]
  have representsAt :
      function.eval
          [(diagonalTemplate function (nestedDiagonalBody depth term)).code] =
        substitutedCode
          (diagonalTemplate function (nestedDiagonalBody depth term)).code := by
    rw [templateCode]
    exact (evaluates _).trans
      (nestedDiagonalTransform_correct depth function term closed)
  exact ⟨function, wellFormed, unary,
    fixedPoint_internal_local function wellFormed unary
      (nestedDiagonalBody depth term)
      (nestedClosedInput_oneParameter depth term closed) representsAt⟩

example (function : PRCode) (depth : Nat) :
    nestedClosedTransform (nestedClosedInput depth
      (.call function (.cons .zero .nil))) =
    substitutedCode (nestedClosedInput depth
      (.call function (.cons .zero .nil))) := by
  exact nestedClosedTransform_correct depth _ (by intro replacement; rfl)

example (function : PRCode) :
    nestedDiagonalTransform (nestedDiagonalInput 2 function
      (.call function (.cons .zero .nil))) =
    substitutedCode (nestedDiagonalInput 2 function
      (.call function (.cons .zero .nil))) := by
  exact nestedDiagonalTransform_correct 2 function _
    (by intro replacement; rfl)

#print axioms nestedCodeTransform_code
#print axioms nestedClosedTransform_code
#print axioms nestedClosedInput_oneParameter
#print axioms nestedDiagonalTransform_code
#print axioms nestedDiagonal_internal_closed

theorem liftSubst_compact_index (depth number index : Nat) :
    liftSubst depth (atZero (compactNumeral number)) index =
      if index < depth then .bound index
      else if index = depth then compactNumeral number
      else .bound (index - 1) := by
  induction depth generalizing index with
  | zero =>
      cases index with
      | zero => rfl
      | succ index => rfl
  | succ depth hypothesis =>
      cases index with
      | zero => rfl
      | succ index =>
          change (liftSubst depth (atZero (compactNumeral number)) index).shift = _
          rw [hypothesis index]
          by_cases less : index < depth
          · have lessSucc : index + 1 < depth + 1 := by omega
            simp only [less, lessSucc, ↓reduceIte, Term.shift, Term.substitute]
          · by_cases equal : index = depth
            · subst index
              simp only [Nat.lt_irrefl, ↓reduceIte, Term.shift,
                compactNumeral_substitute]
            · have greater : depth < index := by omega
              have notLessSucc : ¬ index + 1 < depth + 1 := by omega
              have notEqualSucc : index + 1 ≠ depth + 1 := by omega
              simp only [less, equal, notLessSucc, notEqualSucc,
                ↓reduceIte, Term.shift, Term.substitute]
              congr 1
              omega

mutual
def Term.instantiateDepth (depth number : Nat) : Term → Term
  | .bound index =>
      if index < depth then .bound index
      else if index = depth then compactNumeral number
      else .bound (index - 1)
  | .zero => .zero
  | .successor term => .successor (term.instantiateDepth depth number)
  | .add first second =>
      .add (first.instantiateDepth depth number)
        (second.instantiateDepth depth number)
  | .multiply first second =>
      .multiply (first.instantiateDepth depth number)
        (second.instantiateDepth depth number)
  | .call function arguments =>
      .call function (arguments.instantiateDepth depth number)

def TermArgs.instantiateDepth (depth number : Nat) : TermArgs → TermArgs
  | .nil => .nil
  | .cons head tail =>
      .cons (head.instantiateDepth depth number)
        (tail.instantiateDepth depth number)
end

def Formula.instantiateDepth (depth number : Nat) : Formula → Formula
  | .equal first second =>
      .equal (first.instantiateDepth depth number)
        (second.instantiateDepth depth number)
  | .bottom => .bottom
  | .implies first second =>
      .implies (first.instantiateDepth depth number)
        (second.instantiateDepth depth number)
  | .universal body => .universal (body.instantiateDepth (depth + 1) number)

mutual
theorem Term.instantiateDepth_eq_substitute
    (term : Term) (depth number : Nat) :
    term.instantiateDepth depth number =
      term.substitute (liftSubst depth (atZero (compactNumeral number))) := by
  cases term with
  | bound index =>
      simp only [Term.instantiateDepth, Term.substitute,
        liftSubst_compact_index]
  | zero => rfl
  | successor term =>
      simp only [Term.instantiateDepth, Term.substitute,
        Term.instantiateDepth_eq_substitute]
  | add first second =>
      simp only [Term.instantiateDepth, Term.substitute,
        Term.instantiateDepth_eq_substitute]
  | multiply first second =>
      simp only [Term.instantiateDepth, Term.substitute,
        Term.instantiateDepth_eq_substitute]
  | call function arguments =>
      simp only [Term.instantiateDepth, Term.substitute,
        TermArgs.instantiateDepth_eq_substitute]

theorem TermArgs.instantiateDepth_eq_substitute
    (arguments : TermArgs) (depth number : Nat) :
    arguments.instantiateDepth depth number =
      arguments.substitute (liftSubst depth (atZero (compactNumeral number))) := by
  cases arguments with
  | nil => rfl
  | cons head tail =>
      simp only [TermArgs.instantiateDepth, TermArgs.substitute,
        Term.instantiateDepth_eq_substitute,
        TermArgs.instantiateDepth_eq_substitute]
end

theorem Formula.instantiateDepth_eq_substitute
    (formula : Formula) (depth number : Nat) :
    formula.instantiateDepth depth number =
      formula.substitute (liftSubst depth (atZero (compactNumeral number))) := by
  induction formula generalizing depth with
  | equal first second =>
      simp only [Formula.instantiateDepth, Formula.substitute,
        Term.instantiateDepth_eq_substitute]
  | bottom => rfl
  | implies first second firstHypothesis secondHypothesis =>
      simp only [Formula.instantiateDepth, Formula.substitute,
        firstHypothesis, secondHypothesis]
  | universal body hypothesis =>
      simp only [Formula.instantiateDepth, Formula.substitute,
        liftSubst, hypothesis]

theorem Formula.instantiateDepth_zero (formula : Formula) (number : Nat) :
    formula.instantiateDepth 0 number =
      formula.instantiate (compactNumeral number) := by
  rw [Formula.instantiateDepth_eq_substitute]
  rfl

theorem substitutedCode_of_code_depth (formula : Formula) :
    substitutedCode formula.code =
      (formula.instantiateDepth 0 formula.code).code := by
  rw [substitutedCode_of_code, Formula.instantiateDepth_zero]

def boundDepthCode (number depth index : Nat) : Nat :=
  if index < depth then boundTermCode index
  else if index = depth then compactNumeralBitCode number
  else boundTermCode (index - 1)

theorem boundDepthCode_correct (number depth index : Nat) :
    boundDepthCode number depth index =
      (Term.bound index |>.instantiateDepth depth number).code := by
  simp only [boundDepthCode, Term.instantiateDepth]
  split_ifs <;> simp only [boundTermCode_correct,
    compactNumeralBitCode_correct]

def boundDepthPaired (numberDepth index : Nat) : Nat :=
  boundDepthCode (Kafes.Sayi.left numberDepth)
    (Kafes.Sayi.right numberDepth) index

theorem boundDepthPaired_primrec : Primrec₂ boundDepthPaired := by
  have number : Primrec (fun inputs : Nat × Nat =>
      Kafes.Sayi.left inputs.1) :=
    sayi_left_primrec.comp Primrec.fst
  have depth : Primrec (fun inputs : Nat × Nat =>
      Kafes.Sayi.right inputs.1) :=
    sayi_right_primrec.comp Primrec.fst
  have index : Primrec (fun inputs : Nat × Nat => inputs.2) := Primrec.snd
  have less : PrimrecPred (fun inputs : Nat × Nat =>
      inputs.2 < Kafes.Sayi.right inputs.1) :=
    Primrec.nat_lt.comp index depth
  have equal : PrimrecPred (fun inputs : Nat × Nat =>
      inputs.2 = Kafes.Sayi.right inputs.1) :=
    Primrec.eq.comp index depth
  have keep : Primrec (fun inputs : Nat × Nat =>
      boundTermCode inputs.2) := boundTermCode_primrec.comp index
  have replace : Primrec (fun inputs : Nat × Nat =>
      compactNumeralBitCode (Kafes.Sayi.left inputs.1)) :=
    compactNumeralBitCode_primrec.comp number
  have decrement : Primrec (fun inputs : Nat × Nat =>
      boundTermCode (inputs.2 - 1)) :=
    boundTermCode_primrec.comp
      (Primrec.nat_sub.comp index (Primrec.const 1))
  exact ((Primrec.ite less keep (Primrec.ite equal replace decrement)).of_eq
    (fun _ => rfl)).to₂

theorem boundDepthPaired_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 2 ∧
      ∀ number depth index,
        function.eval [Kafes.Sayi.pair number depth, index] =
          (Term.bound index |>.instantiateDepth depth number).code := by
  obtain ⟨function, wellFormed, binary, evaluates⟩ :=
    PRCode.from_primrec_binary boundDepthPaired_primrec
  refine ⟨function, wellFormed, binary, ?_⟩
  intro number depth index
  rw [evaluates]
  simp only [boundDepthPaired, (Kafes.Sayi.unpair number depth).1,
    (Kafes.Sayi.unpair number depth).2, boundDepthCode_correct]

mutual
theorem Term.instantiateDepth_code_primrec (term : Term) (depth : Nat) :
    Primrec (fun number : Nat =>
      (term.instantiateDepth depth number).code) := by
  cases term with
  | bound index =>
      have paired : Primrec (fun number : Nat =>
          Kafes.Sayi.pair number depth) :=
        sayi_pair_primrec.comp Primrec.id (Primrec.const depth)
      have transformed : Primrec (fun number : Nat =>
          boundDepthPaired (Kafes.Sayi.pair number depth) index) :=
        boundDepthPaired_primrec.comp paired (Primrec.const index)
      exact transformed.of_eq (fun number => by
        change boundDepthCode
          (Kafes.Sayi.left (Kafes.Sayi.pair number depth))
          (Kafes.Sayi.right (Kafes.Sayi.pair number depth)) index = _
        rw [(Kafes.Sayi.unpair number depth).1,
          (Kafes.Sayi.unpair number depth).2, boundDepthCode_correct])
  | zero =>
      exact (Primrec.const 0).of_eq (fun _ => rfl)
  | successor inner =>
      have innerPrimitive := Term.instantiateDepth_code_primrec inner depth
      exact (bitNodeCode_primrec.comp
        (Primrec.const (bitLeafCode 1)) innerPrimitive).of_eq
        (fun _ => rfl)
  | add first second =>
      have firstPrimitive := Term.instantiateDepth_code_primrec first depth
      have secondPrimitive := Term.instantiateDepth_code_primrec second depth
      have body := bitNodeCode_primrec.comp firstPrimitive secondPrimitive
      exact (bitNodeCode_primrec.comp
        (Primrec.const (bitLeafCode 2)) body).of_eq (fun _ => rfl)
  | multiply first second =>
      have firstPrimitive := Term.instantiateDepth_code_primrec first depth
      have secondPrimitive := Term.instantiateDepth_code_primrec second depth
      have body := bitNodeCode_primrec.comp firstPrimitive secondPrimitive
      exact (bitNodeCode_primrec.comp
        (Primrec.const (bitLeafCode 3)) body).of_eq (fun _ => rfl)
  | call function arguments =>
      have argumentPrimitive :=
        TermArgs.instantiateDepth_code_primrec arguments depth
      have body := bitNodeCode_primrec.comp
        (Primrec.const function.code) argumentPrimitive
      exact (bitNodeCode_primrec.comp
        (Primrec.const (bitLeafCode 4)) body).of_eq (fun _ => rfl)

theorem TermArgs.instantiateDepth_code_primrec (arguments : TermArgs)
    (depth : Nat) :
    Primrec (fun number : Nat =>
      (arguments.instantiateDepth depth number).code) := by
  cases arguments with
  | nil => exact (Primrec.const 0).of_eq (fun _ => rfl)
  | cons head tail =>
      have headPrimitive := Term.instantiateDepth_code_primrec head depth
      have tailPrimitive := TermArgs.instantiateDepth_code_primrec tail depth
      exact (bitNodeCode_primrec.comp headPrimitive tailPrimitive).of_eq
        (fun _ => rfl)
end

theorem Formula.instantiateDepth_code_primrec
    (formula : Formula) (depth : Nat) :
    Primrec (fun number : Nat =>
      (formula.instantiateDepth depth number).code) := by
  induction formula generalizing depth with
  | equal first second =>
      have firstPrimitive := Term.instantiateDepth_code_primrec first depth
      have secondPrimitive := Term.instantiateDepth_code_primrec second depth
      exact (equalFormulaCode_primrec.comp firstPrimitive secondPrimitive).of_eq
        (fun _ => rfl)
  | bottom => exact (Primrec.const 0).of_eq (fun _ => rfl)
  | implies first second firstHypothesis secondHypothesis =>
      have body := bitNodeCode_primrec.comp
        (firstHypothesis depth) (secondHypothesis depth)
      exact (bitNodeCode_primrec.comp
        (Primrec.const (bitLeafCode 1)) body).of_eq (fun _ => rfl)
  | universal body hypothesis =>
      exact (universalFormulaCode_primrec.comp (hypothesis (depth + 1))).of_eq
        (fun _ => rfl)

theorem Formula.instantiate_fixed_code (formula : Formula) :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ number, function.eval [number] =
        (formula.instantiate (compactNumeral number)).code := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary
      (Formula.instantiateDepth_code_primrec formula 0)
  exact ⟨function, wellFormed, unary, fun number =>
    (evaluates number).trans
      (congrArg Formula.code (Formula.instantiateDepth_zero formula number))⟩

theorem substitutedCode_closed_formula (formula : Formula)
    (closed : ∀ replacement : Nat → Term,
      formula.substitute replacement = formula) :
    substitutedCode formula.code = formula.code := by
  rw [substitutedCode_of_code]
  exact congrArg Formula.code (closed (atZero
    (compactNumeral formula.code)))

theorem closedFormulaSubstitution_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ formula : Formula,
        (∀ replacement : Nat → Term,
          formula.substitute replacement = formula) →
        function.eval [formula.code] = substitutedCode formula.code := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary (Primrec.id : Primrec (id : Nat → Nat))
  exact ⟨function, wellFormed, unary, fun formula closed =>
    (evaluates _).trans (substitutedCode_closed_formula formula closed).symm⟩

#print axioms substitutedCode_of_code_depth
#print axioms atomicCodeTransform_closed_code
#print axioms boundDepthPaired_code
#print axioms Formula.instantiate_fixed_code
#print axioms closedFormulaSubstitution_code

#print axioms compactNumeral_code_primrec
#print axioms atomicSubstitution_primrec
#print axioms atomicSubstitution_code
#print axioms binderSubstitution_code
#print axioms atomicCodeTransform_code
#print axioms binderCodeTransform_code
#print axioms nestedSubstitution_code

def uniformBitTable (step : Nat → Nat → List Nat → Nat)
    (input limit : Nat) : List Nat :=
  limit.rec [] (fun index table => table ++ [step input index table])

theorem uniformBitTable_primrec
    (step : Nat → Nat → List Nat → Nat)
    (primitive : Primrec₂ (fun input : Nat =>
      fun indexed : Nat × List Nat => step input indexed.1 indexed.2)) :
    Primrec₂ (uniformBitTable step) := by
  have previous : Primrec₂ (fun (_ : Nat) (indexed : Nat × List Nat) =>
      indexed.2) := Primrec.snd.comp₂ Primrec₂.right
  have update : Primrec₂ (fun input : Nat =>
      fun indexed : Nat × List Nat =>
        indexed.2 ++ [step input indexed.1 indexed.2]) :=
    Primrec.list_concat.comp₂ previous primitive
  exact (Primrec.nat_rec (Primrec.const ([] : List Nat)) update).of_eq
    (fun _ _ => rfl)

theorem uniformBitTable_succ (step : Nat → Nat → List Nat → Nat)
    (input index : Nat) :
    uniformBitTable step input (index + 1) =
      uniformBitTable step input index ++
        [step input index (uniformBitTable step input index)] := rfl

theorem uniformBitTable_length (step : Nat → Nat → List Nat → Nat)
    (input limit : Nat) :
    (uniformBitTable step input limit).length = limit := by
  induction limit with
  | zero => rfl
  | succ limit hypothesis =>
      rw [uniformBitTable_succ, List.length_append,
        List.length_singleton, hypothesis]

theorem uniformBitTable_sound (step : Nat → Nat → List Nat → Nat)
    (reference : Nat → Nat → Nat)
    (input limit : Nat)
    (stepSound : ∀ index table, (∀ previous, previous < index →
        table[previous]?.getD 0 = reference input previous) →
      step input index table = reference input index) :
    ∀ index, index < limit →
      (uniformBitTable step input limit)[index]?.getD 0 =
        reference input index := by
  induction limit with
  | zero =>
      intro index smaller
      omega
  | succ limit hypothesis =>
      intro index smaller
      by_cases old : index < limit
      · rw [uniformBitTable_succ,
          List.getElem?_append_left
            (by rw [uniformBitTable_length]; exact old)]
        exact hypothesis index old
      · have same : index = limit := by omega
        subst index
        have hit :
            (uniformBitTable step input (limit + 1))[limit]? =
              some (step input limit (uniformBitTable step input limit)) := by
          simpa only [uniformBitTable_succ, uniformBitTable_length] using
            (List.getElem?_concat_length
              (l := uniformBitTable step input limit)
              (a := step input limit (uniformBitTable step input limit)))
        rw [hit]
        simpa only [Option.getD_some] using
          stepSound limit (uniformBitTable step input limit) hypothesis

def uniformBitOutput (step : Nat → Nat → List Nat → Nat)
    (input : Nat) : Nat :=
  (uniformBitTable step input (input + 1))[input]?.getD 0

theorem uniformBitOutput_primrec (step : Nat → Nat → List Nat → Nat)
    (primitive : Primrec₂ (fun input : Nat =>
      fun indexed : Nat × List Nat => step input indexed.1 indexed.2)) :
    Primrec (uniformBitOutput step) := by
  have table : Primrec (fun input : Nat =>
      uniformBitTable step input (input + 1)) :=
    (uniformBitTable_primrec step primitive).comp
      Primrec.id (Primrec.succ.comp Primrec.id)
  exact (Primrec.option_getD_default.comp
    (Primrec.list_getElem?.comp table Primrec.id)).of_eq (fun _ => rfl)

theorem substitutedCode_primrec_of_uniformBitStep
    (step : Nat → Nat → List Nat → Nat)
    (primitive : Primrec₂ (fun input : Nat =>
      fun indexed : Nat × List Nat => step input indexed.1 indexed.2))
    (stepCorrect : ∀ input index table,
      (∀ previous, previous < index →
        table[previous]?.getD 0 = substitutedCode previous) →
      step input index table = substitutedCode index) :
    Primrec substitutedCode := by
  apply (uniformBitOutput_primrec step primitive).of_eq
  intro input
  exact uniformBitTable_sound step (fun _ index => substitutedCode index)
    input (input + 1) (stepCorrect input) input (by omega)

theorem fixedPoint_internal_of_uniformBitStep
    (step : Nat → Nat → List Nat → Nat)
    (primitive : Primrec₂ (fun input : Nat =>
      fun indexed : Nat × List Nat => step input indexed.1 indexed.2))
    (stepCorrect : ∀ input index table,
      (∀ previous, previous < index →
        table[previous]?.getD 0 = substitutedCode previous) →
      step input index table = substitutedCode index)
    (body : Formula) (onlyParameter : body.OneParameter) :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      (Provable (.implies (fixedPoint function body)
        (body.instantiate
          (compactNumeral (fixedPoint function body).code))) ∧
       Provable (.implies
        (body.instantiate
          (compactNumeral (fixedPoint function body).code))
        (fixedPoint function body))) := by
  obtain ⟨function, wellFormed, unary, represents⟩ :=
    PRCode.from_primrec_unary
      (substitutedCode_primrec_of_uniformBitStep step primitive stepCorrect)
  exact ⟨function, wellFormed, unary,
    fixedPoint_internal function wellFormed unary represents body onlyParameter⟩

#print axioms uniformBitTable_primrec
#print axioms uniformBitTable_sound
#print axioms uniformBitOutput_primrec
#print axioms substitutedCode_primrec_of_uniformBitStep
#print axioms fixedPoint_internal_of_uniformBitStep

def boundEqualityFirstIndex (number : Nat) : Nat :=
  rightChildCode (leftChildCode (rightChildCode number)) / 2

def boundEqualitySecondIndex (number : Nat) : Nat :=
  rightChildCode (rightChildCode (rightChildCode number)) / 2

theorem boundEqualityFirstIndex_primrec : Primrec boundEqualityFirstIndex := by
  exact (Primrec.nat_div.comp
    (rightChildCode_primrec.comp
      (leftChildCode_primrec.comp rightChildCode_primrec))
    (Primrec.const 2)).of_eq (fun _ => rfl)

theorem boundEqualitySecondIndex_primrec : Primrec boundEqualitySecondIndex := by
  exact (Primrec.nat_div.comp
    (rightChildCode_primrec.comp
      (rightChildCode_primrec.comp rightChildCode_primrec))
    (Primrec.const 2)).of_eq (fun _ => rfl)

def boundEqualityCode (first second : Nat) : Nat :=
  equalFormulaCode (boundTermCode first) (boundTermCode second)

theorem boundEqualityCode_correct (first second : Nat) :
    boundEqualityCode first second =
      (Formula.equal (.bound first) (.bound second)).code := by
  rw [boundEqualityCode, boundTermCode_correct, boundTermCode_correct]
  exact equalFormulaCode_correct _ _

theorem boundEqualityCode_primrec : Primrec₂ boundEqualityCode := by
  exact (equalFormulaCode_primrec.comp₂
    (boundTermCode_primrec.comp₂ Primrec₂.left)
    (boundTermCode_primrec.comp₂ Primrec₂.right)).of_eq
      (fun _ _ => rfl)

theorem boundEqualityFirstIndex_code (first second : Nat) :
    boundEqualityFirstIndex (boundEqualityCode first second) = first := by
  simp [boundEqualityFirstIndex, boundEqualityCode,
    equalFormulaCode, boundTermCode, rightChildCode_node,
    leftChildCode_node, bitLeafCode]

theorem boundEqualitySecondIndex_code (first second : Nat) :
    boundEqualitySecondIndex (boundEqualityCode first second) = second := by
  simp [boundEqualitySecondIndex, boundEqualityCode,
    equalFormulaCode, boundTermCode, rightChildCode_node, bitLeafCode]

def boundEqualityRecognized (number : Nat) : Prop :=
  number = boundEqualityCode (boundEqualityFirstIndex number)
    (boundEqualitySecondIndex number)

instance boundEqualityRecognized_decidable :
    DecidablePred boundEqualityRecognized := by
  unfold boundEqualityRecognized
  infer_instance

theorem boundEqualityRecognized_primrec :
    PrimrecPred boundEqualityRecognized := by
  have rebuilt : Primrec (fun number : Nat =>
      boundEqualityCode (boundEqualityFirstIndex number)
        (boundEqualitySecondIndex number)) :=
    boundEqualityCode_primrec.comp boundEqualityFirstIndex_primrec
      boundEqualitySecondIndex_primrec
  exact Primrec.eq.comp Primrec.id rebuilt

theorem boundEqualityRecognized_iff (number : Nat) :
    boundEqualityRecognized number ↔
      ∃ first second, number =
        (Formula.equal (.bound first) (.bound second)).code := by
  constructor
  · intro recognized
    exact ⟨boundEqualityFirstIndex number,
      boundEqualitySecondIndex number,
      recognized.trans (boundEqualityCode_correct _ _)⟩
  · rintro ⟨first, second, same⟩
    rw [← boundEqualityCode_correct] at same
    change number = boundEqualityCode
      (boundEqualityFirstIndex number) (boundEqualitySecondIndex number)
    rw [same, boundEqualityFirstIndex_code, boundEqualitySecondIndex_code]

def boundEqualityTransform (number : Nat) : Nat :=
  if boundEqualityRecognized number then
    equalFormulaCode
      (boundDepthCode number 0 (boundEqualityFirstIndex number))
      (boundDepthCode number 0 (boundEqualitySecondIndex number))
  else 0

theorem boundDepthZero_primrec :
    Primrec₂ (fun number index : Nat => boundDepthCode number 0 index) := by
  have input : Primrec₂ (fun number : Nat => fun (_ : Nat) =>
      Kafes.Sayi.pair number 0) :=
    sayi_pair_primrec.comp₂ Primrec₂.left (Primrec₂.const 0)
  exact (boundDepthPaired_primrec.comp₂ input Primrec₂.right).of_eq
    (fun number index => by
      simp only [boundDepthPaired, (Kafes.Sayi.unpair number 0).1,
        (Kafes.Sayi.unpair number 0).2])

theorem boundEqualityTransform_primrec : Primrec boundEqualityTransform := by
  have first : Primrec (fun number : Nat =>
      boundDepthCode number 0 (boundEqualityFirstIndex number)) :=
    boundDepthZero_primrec.comp Primrec.id
      boundEqualityFirstIndex_primrec
  have second : Primrec (fun number : Nat =>
      boundDepthCode number 0 (boundEqualitySecondIndex number)) :=
    boundDepthZero_primrec.comp Primrec.id
      boundEqualitySecondIndex_primrec
  exact (Primrec.ite boundEqualityRecognized_primrec
    (equalFormulaCode_primrec.comp first second) (Primrec.const 0)).of_eq
      (fun _ => rfl)

theorem boundEqualityTransform_correct (first second : Nat) :
    boundEqualityTransform (boundEqualityCode first second) =
      substitutedCode (boundEqualityCode first second) := by
  have recognized : boundEqualityRecognized
      (boundEqualityCode first second) := by
    simp only [boundEqualityRecognized, boundEqualityFirstIndex_code,
      boundEqualitySecondIndex_code]
  simp only [boundEqualityTransform, recognized, ↓reduceIte]
  rw [boundEqualityFirstIndex_code, boundEqualitySecondIndex_code,
    boundEqualityCode_correct, substitutedCode_of_code_depth]
  simp only [Formula.instantiateDepth, boundDepthCode_correct]
  exact equalFormulaCode_correct _ _

theorem boundEqualityTransform_invalid (number : Nat)
    (invalid : Formula.decode number = none) :
    boundEqualityTransform number = substitutedCode number := by
  have rejected : ¬ boundEqualityRecognized number := by
    intro recognized
    obtain ⟨first, second, same⟩ :=
      (boundEqualityRecognized_iff number).mp recognized
    rw [same, Formula.decode_code] at invalid
    contradiction
  simp [boundEqualityTransform, rejected, substitutedCode, invalid]

theorem boundEqualityTransform_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      (∀ first second, function.eval [boundEqualityCode first second] =
        substitutedCode (boundEqualityCode first second)) ∧
      (∀ number, Formula.decode number = none →
        function.eval [number] = substitutedCode number) := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary boundEqualityTransform_primrec
  exact ⟨function, wellFormed, unary,
    fun first second => (evaluates _).trans
      (boundEqualityTransform_correct first second),
    fun number invalid => (evaluates _).trans
      (boundEqualityTransform_invalid number invalid)⟩

#print axioms boundEqualityTransform_code

theorem universalNest_instantiateDepth (depth initial number : Nat)
    (body : Formula) :
    (universalNest depth body).instantiateDepth initial number =
      universalNest depth (body.instantiateDepth (initial + depth) number) := by
  induction depth generalizing initial with
  | zero => rfl
  | succ depth hypothesis =>
      change Formula.universal
          ((universalNest depth body).instantiateDepth (initial + 1) number) =
        Formula.universal (universalNest depth
          (body.instantiateDepth (initial + (depth + 1)) number))
      rw [hypothesis (initial + 1)]
      rw [show (initial + 1) + depth = initial + (depth + 1) by omega]

def nestedBoundEqualityRecognized (number : Nat) : Prop :=
  boundEqualityRecognized (peelCore number) ∧
    number = universalNestCode (peelPrefix number) (peelCore number)

instance nestedBoundEqualityRecognized_decidable :
    DecidablePred nestedBoundEqualityRecognized := by
  unfold nestedBoundEqualityRecognized
  infer_instance

theorem nestedBoundEqualityRecognized_primrec :
    PrimrecPred nestedBoundEqualityRecognized := by
  have core : PrimrecPred (fun number : Nat =>
      boundEqualityRecognized (peelCore number)) :=
    boundEqualityRecognized_primrec.comp peelCore_primrec
  have rebuilt : Primrec (fun number : Nat =>
      universalNestCode (peelPrefix number) (peelCore number)) :=
    universalNestCode_primrec.comp peelPrefix_primrec peelCore_primrec
  have whole : PrimrecPred (fun number : Nat =>
      number = universalNestCode (peelPrefix number) (peelCore number)) :=
    Primrec.eq.comp Primrec.id rebuilt
  exact PrimrecPred.and core whole

def nestedBoundEqualityTransform (number : Nat) : Nat :=
  if nestedBoundEqualityRecognized number then
    universalNestCode (peelPrefix number)
      (equalFormulaCode
        (boundDepthCode number (peelPrefix number)
          (boundEqualityFirstIndex (peelCore number)))
        (boundDepthCode number (peelPrefix number)
          (boundEqualitySecondIndex (peelCore number))))
  else 0

theorem nestedBoundEqualityTransform_primrec :
    Primrec nestedBoundEqualityTransform := by
  have paired : Primrec (fun number : Nat =>
      Kafes.Sayi.pair number (peelPrefix number)) :=
    sayi_pair_primrec.comp Primrec.id peelPrefix_primrec
  have firstIndex : Primrec (fun number : Nat =>
      boundEqualityFirstIndex (peelCore number)) :=
    boundEqualityFirstIndex_primrec.comp peelCore_primrec
  have secondIndex : Primrec (fun number : Nat =>
      boundEqualitySecondIndex (peelCore number)) :=
    boundEqualitySecondIndex_primrec.comp peelCore_primrec
  have first : Primrec (fun number : Nat =>
      boundDepthCode number (peelPrefix number)
        (boundEqualityFirstIndex (peelCore number))) :=
    (boundDepthPaired_primrec.comp paired firstIndex).of_eq
      (fun number => by
        simp only [boundDepthPaired,
          (Kafes.Sayi.unpair number (peelPrefix number)).1,
          (Kafes.Sayi.unpair number (peelPrefix number)).2])
  have second : Primrec (fun number : Nat =>
      boundDepthCode number (peelPrefix number)
        (boundEqualitySecondIndex (peelCore number))) :=
    (boundDepthPaired_primrec.comp paired secondIndex).of_eq
      (fun number => by
        simp only [boundDepthPaired,
          (Kafes.Sayi.unpair number (peelPrefix number)).1,
          (Kafes.Sayi.unpair number (peelPrefix number)).2])
  have result : Primrec (fun number : Nat =>
      universalNestCode (peelPrefix number)
        (equalFormulaCode
          (boundDepthCode number (peelPrefix number)
            (boundEqualityFirstIndex (peelCore number)))
          (boundDepthCode number (peelPrefix number)
            (boundEqualitySecondIndex (peelCore number))))) :=
    universalNestCode_primrec.comp peelPrefix_primrec
      (equalFormulaCode_primrec.comp first second)
  exact (Primrec.ite nestedBoundEqualityRecognized_primrec
    result (Primrec.const 0)).of_eq (fun _ => rfl)

theorem nestedBoundEqualityTransform_correct (depth first second : Nat) :
    nestedBoundEqualityTransform
      (universalNestCode depth (boundEqualityCode first second)) =
      substitutedCode
        (universalNestCode depth (boundEqualityCode first second)) := by
  let body : Formula := .equal (.bound first) (.bound second)
  have inputCode :
      (universalNest depth body).code =
        universalNestCode depth (boundEqualityCode first second) := by
    calc
      (universalNest depth body).code =
          universalNestCode depth body.code :=
        (universalNestCode_correct depth body).symm
      _ = universalNestCode depth (boundEqualityCode first second) := by
        change universalNestCode depth
          (Formula.equal (.bound first) (.bound second)).code =
            universalNestCode depth (boundEqualityCode first second)
        rw [boundEqualityCode_correct]
  have depthCode : peelPrefix
      (universalNestCode depth (boundEqualityCode first second)) = depth := by
    rw [boundEqualityCode]
    exact peelPrefix_universal_equal depth _ _
  have coreCode : peelCore
      (universalNestCode depth (boundEqualityCode first second)) =
        boundEqualityCode first second := by
    rw [boundEqualityCode]
    exact peelCore_universal_equal depth _ _
  have recognized : nestedBoundEqualityRecognized
      (universalNestCode depth (boundEqualityCode first second)) := by
    constructor
    · rw [coreCode]
      change boundEqualityCode first second =
        boundEqualityCode
          (boundEqualityFirstIndex (boundEqualityCode first second))
          (boundEqualitySecondIndex (boundEqualityCode first second))
      rw [boundEqualityFirstIndex_code, boundEqualitySecondIndex_code]
    · simp only [depthCode, coreCode]
  simp only [nestedBoundEqualityTransform, recognized, ↓reduceIte]
  rw [depthCode, coreCode, boundEqualityFirstIndex_code,
    boundEqualitySecondIndex_code, ← inputCode,
    substitutedCode_of_code_depth,
    universalNest_instantiateDepth]
  simp only [boundDepthCode_correct, equalFormulaCode_correct,
    universalNestCode_correct, Nat.zero_add]
  rfl

theorem nestedBoundEqualityTransform_invalid (number : Nat)
    (invalid : Formula.decode number = none) :
    nestedBoundEqualityTransform number = substitutedCode number := by
  have rejected : ¬ nestedBoundEqualityRecognized number := by
    intro recognized
    obtain ⟨core, rebuilt⟩ := recognized
    obtain ⟨first, second, same⟩ :=
      (boundEqualityRecognized_iff (peelCore number)).mp core
    rw [same, ← boundEqualityCode_correct] at rebuilt
    have code : number =
        (universalNest (peelPrefix number)
          (.equal (.bound first) (.bound second))).code := by
      rw [← universalNestCode_correct, ← boundEqualityCode_correct]
      exact rebuilt
    rw [code, Formula.decode_code] at invalid
    contradiction
  simp [nestedBoundEqualityTransform, rejected, substitutedCode, invalid]

theorem nestedBoundEqualityTransform_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      (∀ depth first second,
        function.eval [universalNestCode depth
          (boundEqualityCode first second)] =
          substitutedCode (universalNestCode depth
            (boundEqualityCode first second))) ∧
      (∀ number, Formula.decode number = none →
        function.eval [number] = substitutedCode number) := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    PRCode.from_primrec_unary nestedBoundEqualityTransform_primrec
  exact ⟨function, wellFormed, unary,
    fun depth first second => (evaluates _).trans
      (nestedBoundEqualityTransform_correct depth first second),
    fun number invalid => (evaluates _).trans
      (nestedBoundEqualityTransform_invalid number invalid)⟩

#print axioms nestedBoundEqualityTransform_code

def prSyntaxZeroShape (number : Nat) : Nat :=
  bitNodeCode 0 (bitLeafCode (rightChildCode number / 2))

def prSyntaxFirst (number : Nat) : Nat :=
  leftChildCode (rightChildCode number)

def prSyntaxRest (number : Nat) : Nat :=
  rightChildCode (rightChildCode number)

def prSyntaxSecond (number : Nat) : Nat :=
  leftChildCode (prSyntaxRest number)

def prSyntaxProjectionShape (number : Nat) : Nat :=
  bitNodeCode (bitLeafCode 1)
    (bitNodeCode (bitLeafCode (prSyntaxFirst number / 2))
      (bitLeafCode (prSyntaxRest number / 2)))

def prSyntaxCompositeShape (tag number : Nat) : Nat :=
  bitNodeCode (bitLeafCode tag)
    (bitNodeCode (prSyntaxFirst number)
      (bitNodeCode (prSyntaxSecond number)
        (bitLeafCode (rightChildCode (prSyntaxRest number) / 2))))

theorem prSyntaxZeroShape_primrec : Primrec prSyntaxZeroShape := by
  have arity : Primrec (fun number : Nat =>
      bitLeafCode (rightChildCode number / 2)) :=
    bitLeafCode_primrec.comp (Primrec.nat_div.comp
      rightChildCode_primrec (Primrec.const 2))
  exact (bitNodeCode_primrec.comp (Primrec.const 0) arity).of_eq
    (fun _ => rfl)

theorem prSyntaxFirst_primrec : Primrec prSyntaxFirst :=
  (leftChildCode_primrec.comp rightChildCode_primrec).of_eq
    (fun _ => rfl)

theorem prSyntaxRest_primrec : Primrec prSyntaxRest :=
  (rightChildCode_primrec.comp rightChildCode_primrec).of_eq
    (fun _ => rfl)

theorem prSyntaxSecond_primrec : Primrec prSyntaxSecond :=
  (leftChildCode_primrec.comp prSyntaxRest_primrec).of_eq
    (fun _ => rfl)

theorem prSyntaxProjectionShape_primrec :
    Primrec prSyntaxProjectionShape := by
  have first : Primrec (fun number : Nat =>
      bitLeafCode (prSyntaxFirst number / 2)) :=
    bitLeafCode_primrec.comp (Primrec.nat_div.comp
      prSyntaxFirst_primrec (Primrec.const 2))
  have second : Primrec (fun number : Nat =>
      bitLeafCode (prSyntaxRest number / 2)) :=
    bitLeafCode_primrec.comp (Primrec.nat_div.comp
      prSyntaxRest_primrec (Primrec.const 2))
  have body : Primrec (fun number : Nat =>
      bitNodeCode (bitLeafCode (prSyntaxFirst number / 2))
        (bitLeafCode (prSyntaxRest number / 2))) :=
    bitNodeCode_primrec.comp first second
  exact (bitNodeCode_primrec.comp
    (Primrec.const (bitLeafCode 1)) body).of_eq (fun _ => rfl)

theorem prSyntaxCompositeShape_primrec (tag : Nat) :
    Primrec (prSyntaxCompositeShape tag) := by
  have arity : Primrec (fun number : Nat =>
      bitLeafCode (rightChildCode (prSyntaxRest number) / 2)) :=
    bitLeafCode_primrec.comp (Primrec.nat_div.comp
      (rightChildCode_primrec.comp prSyntaxRest_primrec)
      (Primrec.const 2))
  have inner : Primrec (fun number : Nat =>
      bitNodeCode (prSyntaxSecond number)
        (bitLeafCode (rightChildCode (prSyntaxRest number) / 2))) :=
    bitNodeCode_primrec.comp prSyntaxSecond_primrec arity
  have body : Primrec (fun number : Nat =>
      bitNodeCode (prSyntaxFirst number)
        (bitNodeCode (prSyntaxSecond number)
          (bitLeafCode (rightChildCode (prSyntaxRest number) / 2)))) :=
    bitNodeCode_primrec.comp prSyntaxFirst_primrec inner
  exact (bitNodeCode_primrec.comp
    (Primrec.const (bitLeafCode tag)) body).of_eq (fun _ => rfl)

def prSyntaxFlag (divisor : Nat) (table : List Nat) (code : Nat) : Prop :=
  ((table[code]?.getD 0 / divisor) % 2) = 1

instance prSyntaxFlag_decidable (divisor : Nat) :
    DecidableRel (prSyntaxFlag divisor) := by
  unfold prSyntaxFlag
  infer_instance

theorem prSyntaxFlag_primrec (divisor : Nat) :
    PrimrecRel (prSyntaxFlag divisor) := by
  have entry : Primrec (fun pair : List Nat × Nat =>
      pair.1[pair.2]?.getD 0) :=
    Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
  have quotient : Primrec (fun pair : List Nat × Nat =>
      pair.1[pair.2]?.getD 0 / divisor) :=
    Primrec.nat_div.comp entry (Primrec.const divisor)
  have parity : Primrec (fun pair : List Nat × Nat =>
      (pair.1[pair.2]?.getD 0 / divisor) % 2) :=
    Primrec.nat_mod.comp quotient (Primrec.const 2)
  exact Primrec.eq.comp parity (Primrec.const 1)

def prSyntaxCodeValid (number : Nat) (table : List Nat) : Prop :=
  number = 0 ∨
    number = prSyntaxZeroShape number ∨
    number = prSyntaxProjectionShape number ∨
    (number = prSyntaxCompositeShape 2 number ∧
      prSyntaxFlag 1 table (prSyntaxFirst number) ∧
      prSyntaxFlag 2 table (prSyntaxSecond number)) ∨
    (number = prSyntaxCompositeShape 3 number ∧
      prSyntaxFlag 1 table (prSyntaxFirst number) ∧
      prSyntaxFlag 1 table (prSyntaxSecond number))

def prSyntaxArgsValid (number : Nat) (table : List Nat) : Prop :=
  number = 0 ∨
    (number % 2 = 1 ∧
      prSyntaxFlag 1 table (leftChildCode number) ∧
      prSyntaxFlag 2 table (rightChildCode number))

instance prSyntaxCodeValid_decidable : DecidableRel prSyntaxCodeValid := by
  unfold prSyntaxCodeValid
  infer_instance

instance prSyntaxArgsValid_decidable : DecidableRel prSyntaxArgsValid := by
  unfold prSyntaxArgsValid
  infer_instance

def prSyntaxStep (number : Nat) (table : List Nat) : Nat :=
  (if prSyntaxCodeValid number table then 1 else 0) +
    (if prSyntaxArgsValid number table then 2 else 0)

theorem prSyntaxFlag_at_primrec (divisor : Nat)
    (selector : Nat → Nat) (primitive : Primrec selector) :
    PrimrecPred (fun input : Nat × List Nat =>
      prSyntaxFlag divisor input.2 (selector input.1)) :=
  (prSyntaxFlag_primrec divisor).comp Primrec.snd
    (primitive.comp Primrec.fst)

theorem prSyntaxShape_primrec (shape : Nat → Nat)
    (primitive : Primrec shape) :
    PrimrecPred (fun input : Nat × List Nat =>
      input.1 = shape input.1) :=
  Primrec.eq.comp Primrec.fst (primitive.comp Primrec.fst)

theorem prSyntaxCodeValid_primrec :
    PrimrecPred (fun input : Nat × List Nat =>
      prSyntaxCodeValid input.1 input.2) := by
  have zero : PrimrecPred (fun input : Nat × List Nat =>
      input.1 = 0) := Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have zeroShape := prSyntaxShape_primrec
    prSyntaxZeroShape prSyntaxZeroShape_primrec
  have projection := prSyntaxShape_primrec
    prSyntaxProjectionShape prSyntaxProjectionShape_primrec
  have composition := prSyntaxShape_primrec
    (prSyntaxCompositeShape 2) (prSyntaxCompositeShape_primrec 2)
  have recursion := prSyntaxShape_primrec
    (prSyntaxCompositeShape 3) (prSyntaxCompositeShape_primrec 3)
  have first := prSyntaxFlag_at_primrec 1
    prSyntaxFirst prSyntaxFirst_primrec
  have args := prSyntaxFlag_at_primrec 2
    prSyntaxSecond prSyntaxSecond_primrec
  have second := prSyntaxFlag_at_primrec 1
    prSyntaxSecond prSyntaxSecond_primrec
  exact zero.or (zeroShape.or (projection.or
    ((composition.and (first.and args)).or
      (recursion.and (first.and second)))))

theorem prSyntaxArgsValid_primrec :
    PrimrecPred (fun input : Nat × List Nat =>
      prSyntaxArgsValid input.1 input.2) := by
  have zero : PrimrecPred (fun input : Nat × List Nat =>
      input.1 = 0) := Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have parity : PrimrecPred (fun input : Nat × List Nat =>
      input.1 % 2 = 1) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.const 1)
  have head := prSyntaxFlag_at_primrec 1
    leftChildCode leftChildCode_primrec
  have tail := prSyntaxFlag_at_primrec 2
    rightChildCode rightChildCode_primrec
  exact zero.or (parity.and (head.and tail))

theorem prSyntaxStep_primrec : Primrec₂ prSyntaxStep := by
  have code : Primrec (fun input : Nat × List Nat =>
      if prSyntaxCodeValid input.1 input.2 then 1 else 0) :=
    Primrec.ite prSyntaxCodeValid_primrec
      (Primrec.const 1) (Primrec.const 0)
  have args : Primrec (fun input : Nat × List Nat =>
      if prSyntaxArgsValid input.1 input.2 then 2 else 0) :=
    Primrec.ite prSyntaxArgsValid_primrec
      (Primrec.const 2) (Primrec.const 0)
  exact (Primrec.nat_add.comp code args).to₂.of_eq
    (fun _ _ => rfl)

def prSyntaxNumeric (number : Nat) : Nat :=
  uniformBitOutput (fun _ index table => prSyntaxStep index table) number

theorem prSyntaxNumeric_primrec : Primrec prSyntaxNumeric := by
  have step : Primrec₂ (fun (_ : Nat) (indexed : Nat × List Nat) =>
      prSyntaxStep indexed.1 indexed.2) :=
    (show Primrec (fun indexed : Nat × List Nat =>
      prSyntaxStep indexed.1 indexed.2) from prSyntaxStep_primrec).comp₂
        Primrec₂.right
  exact (uniformBitOutput_primrec _ step).of_eq (fun _ => rfl)

#print axioms prSyntaxStep_primrec
#print axioms prSyntaxNumeric_primrec

def uniformSyntaxTable {α : Type} (step : Nat → Nat → List α → α)
    (input limit : Nat) : List α :=
  limit.rec [] (fun index table => table ++ [step input index table])

theorem uniformSyntaxTable_primrec {α : Type} [Primcodable α]
    (step : Nat → Nat → List α → α)
    (primitive : Primrec₂ (fun input : Nat =>
      fun indexed : Nat × List α => step input indexed.1 indexed.2)) :
    Primrec₂ (uniformSyntaxTable step) := by
  have previous : Primrec₂ (fun (_ : Nat) (indexed : Nat × List α) =>
      indexed.2) := Primrec.snd.comp₂ Primrec₂.right
  have update : Primrec₂ (fun input : Nat =>
      fun indexed : Nat × List α =>
        indexed.2 ++ [step input indexed.1 indexed.2]) :=
    Primrec.list_concat.comp₂ previous primitive
  exact (Primrec.nat_rec (Primrec.const ([] : List α)) update).of_eq
    (fun _ _ => rfl)

theorem uniformSyntaxTable_succ {α : Type}
    (step : Nat → Nat → List α → α) (input index : Nat) :
    uniformSyntaxTable step input (index + 1) =
      uniformSyntaxTable step input index ++
        [step input index (uniformSyntaxTable step input index)] := rfl

theorem uniformSyntaxTable_length {α : Type}
    (step : Nat → Nat → List α → α) (input limit : Nat) :
    (uniformSyntaxTable step input limit).length = limit := by
  induction limit with
  | zero => rfl
  | succ limit hypothesis =>
      rw [uniformSyntaxTable_succ, List.length_append,
        List.length_singleton, hypothesis]

theorem uniformSyntaxTable_sound {α : Type}
    (step : Nat → Nat → List α → α)
    (reference : Nat → Nat → α) (input limit : Nat)
    (stepSound : ∀ index table, (∀ previous, previous < index →
        table[previous]? = some (reference input previous)) →
      step input index table = reference input index) :
    ∀ index, index < limit →
      (uniformSyntaxTable step input limit)[index]? =
        some (reference input index) := by
  induction limit with
  | zero =>
      intro index smaller
      omega
  | succ limit hypothesis =>
      intro index smaller
      by_cases old : index < limit
      · rw [uniformSyntaxTable_succ,
          List.getElem?_append_left
            (by rw [uniformSyntaxTable_length]; exact old)]
        exact hypothesis index old
      · have same : index = limit := by omega
        subst index
        have hit :
            (uniformSyntaxTable step input (limit + 1))[limit]? =
              some (step input limit (uniformSyntaxTable step input limit)) := by
          simpa only [uniformSyntaxTable_succ, uniformSyntaxTable_length] using
            (List.getElem?_concat_length
              (l := uniformSyntaxTable step input limit)
              (a := step input limit (uniformSyntaxTable step input limit)))
        rw [hit, stepSound limit (uniformSyntaxTable step input limit) hypothesis]

#print axioms uniformSyntaxTable_primrec
#print axioms uniformSyntaxTable_sound

def syntaxPack (term arguments formula : Nat) : Nat :=
  Kafes.Sayi.pair term (Kafes.Sayi.pair arguments formula)

def syntaxTerm (entry : Nat) : Nat := Kafes.Sayi.left entry
def syntaxArguments (entry : Nat) : Nat :=
  Kafes.Sayi.left (Kafes.Sayi.right entry)
def syntaxFormula (entry : Nat) : Nat :=
  Kafes.Sayi.right (Kafes.Sayi.right entry)

theorem syntaxPack_term (term arguments formula : Nat) :
    syntaxTerm (syntaxPack term arguments formula) = term := by
  simp only [syntaxTerm, syntaxPack, (Kafes.Sayi.unpair _ _).1]

theorem syntaxPack_arguments (term arguments formula : Nat) :
    syntaxArguments (syntaxPack term arguments formula) = arguments := by
  simp only [syntaxArguments, syntaxPack, (Kafes.Sayi.unpair _ _).1,
    (Kafes.Sayi.unpair _ _).2]

theorem syntaxPack_formula (term arguments formula : Nat) :
    syntaxFormula (syntaxPack term arguments formula) = formula := by
  simp only [syntaxFormula, syntaxPack, (Kafes.Sayi.unpair _ _).2]

theorem syntaxPack_primrec :
    Primrec (fun input : Nat × (Nat × Nat) =>
      syntaxPack input.1 input.2.1 input.2.2) := by
  have tail : Primrec (fun input : Nat × (Nat × Nat) =>
      Kafes.Sayi.pair input.2.1 input.2.2) :=
    sayi_pair_primrec.comp
      (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  exact (sayi_pair_primrec.comp Primrec.fst tail).of_eq (fun _ => rfl)

theorem syntaxTerm_primrec : Primrec syntaxTerm :=
  sayi_left_primrec.of_eq (fun _ => rfl)

theorem syntaxArguments_primrec : Primrec syntaxArguments :=
  (sayi_left_primrec.comp sayi_right_primrec).of_eq (fun _ => rfl)

theorem syntaxFormula_primrec : Primrec syntaxFormula :=
  (sayi_right_primrec.comp sayi_right_primrec).of_eq (fun _ => rfl)

def syntaxReadRow (table : List (List Nat)) (code depth : Nat) : Nat :=
  (table[code]?.getD [])[depth]?.getD 0

theorem syntaxReadRow_primrec :
    Primrec (fun input : List (List Nat) × (Nat × Nat) =>
      syntaxReadRow input.1 input.2.1 input.2.2) := by
  have code : Primrec (fun input : List (List Nat) × (Nat × Nat) =>
      input.2.1) := Primrec.fst.comp Primrec.snd
  have depth : Primrec (fun input : List (List Nat) × (Nat × Nat) =>
      input.2.2) := Primrec.snd.comp Primrec.snd
  have row : Primrec (fun input : List (List Nat) × (Nat × Nat) =>
      input.1[input.2.1]?.getD []) :=
    Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp Primrec.fst code)
  exact (Primrec.option_getD_default.comp
    (Primrec.list_getElem?.comp row depth)).of_eq (fun _ => rfl)

def syntaxUnaryValue (tag child : Nat) : Nat :=
  if child = 0 then 0
  else bitNodeCode (bitLeafCode tag) (child - 1) + 1

def syntaxBinaryValue (first second : Nat) : Nat :=
  if first = 0 ∨ second = 0 then 0
  else bitNodeCode (first - 1) (second - 1) + 1

theorem syntaxUnaryValue_primrec : Primrec₂ syntaxUnaryValue := by
  have empty : PrimrecPred (fun input : Nat × Nat => input.2 = 0) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 0)
  have output : Primrec (fun input : Nat × Nat =>
      bitNodeCode (bitLeafCode input.1) (input.2 - 1) + 1) := by
    have tag : Primrec (fun input : Nat × Nat =>
        bitLeafCode input.1) := bitLeafCode_primrec.comp Primrec.fst
    have child : Primrec (fun input : Nat × Nat => input.2 - 1) :=
      Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)
    exact Primrec.succ.comp (bitNodeCode_primrec.comp tag child)
  exact (Primrec.ite empty (Primrec.const 0) output).to₂.of_eq
    (fun _ _ => rfl)

theorem syntaxBinaryValue_primrec : Primrec₂ syntaxBinaryValue := by
  have empty : PrimrecPred (fun input : Nat × Nat =>
      input.1 = 0 ∨ input.2 = 0) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const 0)).or
      (Primrec.eq.comp Primrec.snd (Primrec.const 0))
  have first : Primrec (fun input : Nat × Nat => input.1 - 1) :=
    Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
  have second : Primrec (fun input : Nat × Nat => input.2 - 1) :=
    Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)
  have output : Primrec (fun input : Nat × Nat =>
      bitNodeCode (input.1 - 1) (input.2 - 1) + 1) :=
    Primrec.succ.comp (bitNodeCode_primrec.comp first second)
  exact (Primrec.ite empty (Primrec.const 0) output).to₂.of_eq
    (fun _ _ => rfl)

#print axioms syntaxPack_primrec
#print axioms syntaxReadRow_primrec
#print axioms syntaxUnaryValue_primrec
#print axioms syntaxBinaryValue_primrec

theorem bitNodeCode_children_lt (first second : Nat) :
    first < bitNodeCode first second ∧
      second < bitNodeCode first second := by
  have left := Kafes.Sayi.left_le (Kafes.Sayi.pair first second)
  have right := Kafes.Sayi.right_le (Kafes.Sayi.pair first second)
  rw [(Kafes.Sayi.unpair first second).1] at left
  rw [(Kafes.Sayi.unpair first second).2] at right
  unfold bitNodeCode
  omega

theorem prSyntaxZeroShape_iff (number : Nat) :
    number = prSyntaxZeroShape number ↔
      ∃ arity, Kafes.Sayi.treeOf number =
        .node (.leaf 0) (.leaf arity) := by
  constructor
  · intro same
    refine ⟨rightChildCode number / 2, ?_⟩
    have code : prSyntaxZeroShape number =
        (Kafes.Sayi.Tree.node (.leaf 0)
          (.leaf (rightChildCode number / 2))).code := rfl
    simpa only [code, Kafes.Sayi.treeOf_code] using
      (congrArg Kafes.Sayi.treeOf same)
  · rintro ⟨arity, same⟩
    have code := tree_code_of number
    rw [same] at code
    have input : number = bitNodeCode 0 (bitLeafCode arity) := code.symm
    rw [input, prSyntaxZeroShape, rightChildCode_node]
    simp [bitLeafCode]

theorem prSyntaxProjectionShape_iff (number : Nat) :
    number = prSyntaxProjectionShape number ↔
      ∃ arity index, Kafes.Sayi.treeOf number =
        .node (.leaf 1) (.node (.leaf arity) (.leaf index)) := by
  constructor
  · intro same
    refine ⟨prSyntaxFirst number / 2, prSyntaxRest number / 2, ?_⟩
    have code : prSyntaxProjectionShape number =
        (Kafes.Sayi.Tree.node (.leaf 1)
          (.node (.leaf (prSyntaxFirst number / 2))
            (.leaf (prSyntaxRest number / 2)))).code := rfl
    simpa only [code, Kafes.Sayi.treeOf_code] using
      (congrArg Kafes.Sayi.treeOf same)
  · rintro ⟨arity, index, same⟩
    have code := tree_code_of number
    rw [same] at code
    have input : number = bitNodeCode (bitLeafCode 1)
        (bitNodeCode (bitLeafCode arity) (bitLeafCode index)) := code.symm
    rw [input, prSyntaxProjectionShape]
    simp [prSyntaxFirst, prSyntaxRest,
      leftChildCode_node, rightChildCode_node, bitLeafCode]

theorem prSyntaxCompositeShape_iff (tag number : Nat) :
    number = prSyntaxCompositeShape tag number ↔
      ∃ outer inners arity, Kafes.Sayi.treeOf number =
        .node (.leaf tag) (.node outer (.node inners (.leaf arity))) := by
  constructor
  · intro same
    refine ⟨Kafes.Sayi.treeOf (prSyntaxFirst number),
      Kafes.Sayi.treeOf (prSyntaxSecond number),
      rightChildCode (prSyntaxRest number) / 2, ?_⟩
    have code : prSyntaxCompositeShape tag number =
        (Kafes.Sayi.Tree.node (.leaf tag)
          (.node (Kafes.Sayi.treeOf (prSyntaxFirst number))
            (.node (Kafes.Sayi.treeOf (prSyntaxSecond number))
              (.leaf (rightChildCode (prSyntaxRest number) / 2))))).code := by
      simp only [Kafes.Sayi.Tree.code, tree_code_of]
      rfl
    simpa only [code, Kafes.Sayi.treeOf_code] using
      (congrArg Kafes.Sayi.treeOf same)
  · rintro ⟨outer, inners, arity, same⟩
    have code := tree_code_of number
    rw [same] at code
    have input : number =
        bitNodeCode (bitLeafCode tag)
          (bitNodeCode outer.code
            (bitNodeCode inners.code (bitLeafCode arity))) := code.symm
    rw [input, prSyntaxCompositeShape]
    simp [prSyntaxFirst, prSyntaxRest, prSyntaxSecond,
      leftChildCode_node, rightChildCode_node, bitLeafCode]

#print axioms prSyntaxCompositeShape_iff

def prSyntaxTruth (number : Nat) : Nat :=
  (if PRCode.decode number ≠ none then 1 else 0) +
    (if PRArgs.decode number ≠ none then 2 else 0)

theorem prSyntaxFlag_truth (table : List Nat) (number : Nat)
    (same : table[number]?.getD 0 = prSyntaxTruth number) :
    (prSyntaxFlag 1 table number ↔ PRCode.decode number ≠ none) ∧
      (prSyntaxFlag 2 table number ↔ PRArgs.decode number ≠ none) := by
  have first : prSyntaxFlag 1 table number ↔
      PRCode.decode number ≠ none := by
    simp only [prSyntaxFlag, Nat.div_one, same, prSyntaxTruth]
    by_cases code : PRCode.decode number ≠ none <;>
      by_cases args : PRArgs.decode number ≠ none <;>
      simp [code, args]
  have second : prSyntaxFlag 2 table number ↔
      PRArgs.decode number ≠ none := by
    simp only [prSyntaxFlag, same, prSyntaxTruth]
    by_cases code : PRCode.decode number ≠ none <;>
      by_cases args : PRArgs.decode number ≠ none <;>
      simp [code, args]
  exact ⟨first, second⟩

theorem prSyntaxNumeric_zero : prSyntaxNumeric 0 = 3 := by
  decide

#guard prSyntaxNumeric 1 == 3

#print axioms prSyntaxFlag_truth

theorem prArgsDecode_node_iff (number : Nat) :
    PRArgs.decode number ≠ none ↔
      number = 0 ∨
        (number % 2 = 1 ∧
          PRCode.decode (leftChildCode number) ≠ none ∧
          PRArgs.decode (rightChildCode number) ≠ none) := by
  cases tree : Kafes.Sayi.treeOf number with
  | leaf value =>
      have coded : number = 2 * value := by
        have same := tree_code_of number
        rw [tree] at same
        exact same.symm
      have decoded : PRArgs.decode number = PRArgs.ofTree (.leaf value) := by
        change Kafes.Sayi.Coded.ofTree (Kafes.Sayi.treeOf number) = _
        rw [tree]
        rfl
      cases value with
      | zero =>
          have zero : number = 0 := by omega
          rw [decoded]
          simp only [PRArgs.ofTree, zero, true_or]
          simp
      | succ value =>
          have notZero : number ≠ 0 := by omega
          have notOdd : number % 2 ≠ 1 := by omega
          simp only [decoded, PRArgs.ofTree, notZero, notOdd,
            false_and, or_false, ne_eq, not_true_eq_false]
  | node first second =>
      have coded : number = bitNodeCode first.code second.code := by
        have same := tree_code_of number
        rw [tree] at same
        exact same.symm
      have odd : number % 2 = 1 := by
        rw [coded]
        unfold bitNodeCode
        omega
      have notZero : number ≠ 0 := by omega
      have firstCode : leftChildCode number = first.code := by
        rw [coded, leftChildCode_node]
      have secondCode : rightChildCode number = second.code := by
        rw [coded, rightChildCode_node]
      have head : PRCode.decode (leftChildCode number) =
          PRCode.ofTree first := by
        rw [firstCode, PRCode.decode, Kafes.Sayi.decode,
          Kafes.Sayi.treeOf_code]
        rfl
      have tail : PRArgs.decode (rightChildCode number) =
          PRArgs.ofTree second := by
        rw [secondCode, PRArgs.decode, Kafes.Sayi.decode,
          Kafes.Sayi.treeOf_code]
        rfl
      have decoded : PRArgs.decode number =
          PRArgs.ofTree (.node first second) := by
        change Kafes.Sayi.Coded.ofTree (Kafes.Sayi.treeOf number) = _
        rw [tree]
        rfl
      rw [decoded, head, tail]
      simp only [notZero, odd, false_or, true_and]
      cases firstValid : PRCode.ofTree first <;>
        cases secondValid : PRArgs.ofTree second <;>
        simp [PRArgs.ofTree, firstValid, secondValid]

#print axioms prArgsDecode_node_iff
end Kafes.Aritmetik
