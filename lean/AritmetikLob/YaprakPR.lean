import Aritmetik.CantorAksiyomTumPR
import Aritmetik.CantorAritAksiyomPR
import Aritmetik.CantorAksiyomPR
import Aritmetik.CantorIlkelAksiyomPR
import Aritmetik.CantorIndeksArgPR
import Aritmetik.CantorOzyinelemeAksiyomPR
import Aritmetik.BitKodDonusum
import Aritmetik.KodlamaKanonik

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

theorem lobTaggedBody_certificate (tag : Nat)
    (bodyValid : Nat → Bool) (input : Nat)
    (accepted : cantorTaggedValid bodyValid tag
      (bitToCantorCode input) = true) :
    ∃ body : Tree,
      input = (Tree.node (.leaf tag) body).code ∧
      bodyValid (cantorTreeCode body) = true := by
  let tree := cantorTreeOf (bitToCantorCode input)
  have encoded : bitToCantorCode input = cantorTreeCode tree := by
    dsimp [tree]
    exact (cantorTreeCode_of _).symm
  have certified : cantorTaggedValid bodyValid tag
      (cantorTreeCode tree) = true := by
    rw [← encoded]
    exact accepted
  have classified := cantorTaggedValid_correct bodyValid
    (fun body => bodyValid (cantorTreeCode body)) (fun _ => rfl) tag tree
  rw [certified] at classified
  cases shape : tree with
  | leaf _ => simp [shape] at classified
  | node first body =>
      rw [shape] at classified encoded
      cases first with
      | node _ _ => simp at classified
      | leaf foundTag =>
          by_cases matched : foundTag = tag
          · subst foundTag
            simp at classified
            refine ⟨body, ?_, classified⟩
            calc
              input = cantorToBitCode (bitToCantorCode input) :=
                (bitToCantorCode_right_inverse input).symm
              _ = cantorToBitCode
                  (cantorTreeCode (.node (.leaf tag) body)) := by
                rw [encoded]
              _ = (Tree.node (.leaf tag) body).code :=
                cantorToBitCode_of_tree _
          · simp [matched] at classified

def lobUnaryTermConclusion (tag : Nat) (formulaCode : Nat → Nat)
    (input : Nat) : Nat :=
  let treeCode := bitToCantorCode input
  if cantorTaggedValid cantorTermValid tag treeCode then
    formulaCode (cantorRight (treeCode / 2))
  else 0

theorem lobUnaryTermConclusion_primrec (tag : Nat)
    (formulaCode : Nat → Nat) (formulaPrimitive : Primrec formulaCode) :
    Primrec (lobUnaryTermConclusion tag formulaCode) := by
  have checked : PrimrecPred (fun input : Nat =>
      cantorTaggedValid cantorTermValid tag (bitToCantorCode input) = true) :=
    Primrec.eq.comp
      ((cantorUnaryTermAxiomValid_primrec tag).comp bitToCantorCode_primrec)
      (Primrec.const true)
  have body : Primrec (fun input : Nat =>
      cantorRight (bitToCantorCode input / 2)) :=
    cantorRight_primrec.comp
      (Primrec.nat_div.comp bitToCantorCode_primrec (Primrec.const 2))
  exact (Primrec.ite checked (formulaPrimitive.comp body)
    (Primrec.const 0)).of_eq (fun _ => rfl)

theorem lobUnaryTermConclusion_complete (tag : Nat)
    (formulaCode : Nat → Nat) (term : Term) :
    lobUnaryTermConclusion tag formulaCode
        ((Tree.node (.leaf tag) term.toTree).code) =
      formulaCode term.cantorCode := by
  have converted : bitToCantorCode
      ((Tree.node (.leaf tag) term.toTree).code) =
        cantorTreeCode (.node (.leaf tag) term.toTree) :=
    bitToCantorCode_of_tree _
  have valid : cantorTaggedValid cantorTermValid tag
      (cantorTreeCode (.node (.leaf tag) term.toTree)) = true := by
    rw [cantorTaggedValid_correct cantorTermValid
      (fun body => (Term.ofTree body).isSome)
      (fun body => by simpa only [cantorTreeOf_code] using
        cantorTermValid_correct (cantorTreeCode body)) tag _]
    simp [Term.ofTree_toTree]
  have body : cantorRight
      (cantorTreeCode (.node (.leaf tag) term.toTree) / 2) =
        term.cantorCode := by
    have half : cantorTreeCode (.node (.leaf tag) term.toTree) / 2 =
        cantorPair (cantorTreeCode (.leaf tag)) (cantorTreeCode term.toTree) := by
      simp only [cantorTreeCode]
      omega
    rw [half, cantorRight_pair]
    rfl
  simp only [lobUnaryTermConclusion, converted, valid, ite_true, body]

theorem lobUnaryTermConclusion_certificate (tag : Nat)
    (formulaCode : Nat → Nat) (input : Nat)
    (accepted : lobUnaryTermConclusion tag formulaCode input ≠ 0) :
    ∃ term : Term,
      input = (Tree.node (.leaf tag) term.toTree).code := by
  let tree := cantorTreeOf (bitToCantorCode input)
  have encoded : bitToCantorCode input = cantorTreeCode tree := by
    dsimp [tree]
    exact (cantorTreeCode_of _).symm
  have certified : cantorTaggedValid cantorTermValid tag
      (cantorTreeCode tree) = true := by
    by_contra rejected
    have falseCheck : cantorTaggedValid cantorTermValid tag
        (cantorTreeCode tree) = false := by
      cases check : cantorTaggedValid cantorTermValid tag
          (cantorTreeCode tree) <;> simp_all
    exact accepted (by simp [lobUnaryTermConclusion, encoded, falseCheck])
  have termCorrect : ∀ body,
      cantorTermValid (cantorTreeCode body) =
        (Term.ofTree body).isSome := by
    intro body
    simpa only [cantorTreeOf_code] using
      cantorTermValid_correct (cantorTreeCode body)
  have classified := cantorTaggedValid_correct cantorTermValid
    (fun body => (Term.ofTree body).isSome) termCorrect tag tree
  rw [certified] at classified
  cases shape : tree with
  | leaf _ => simp [shape] at classified
  | node first body =>
      rw [shape] at classified encoded
      cases first with
      | node _ _ => simp at classified
      | leaf foundTag =>
          by_cases matched : foundTag = tag
          · subst foundTag
            simp at classified
            cases decoded : Term.ofTree body with
            | none => simp [decoded] at classified
            | some term =>
                have canonical : term.toTree = body :=
                  Term.toTree_of_ofTree term body decoded
                refine ⟨term, ?_⟩
                calc
                  input = cantorToBitCode (bitToCantorCode input) :=
                    (bitToCantorCode_right_inverse input).symm
                  _ = cantorToBitCode
                      (cantorTreeCode (.node (.leaf tag) term.toTree)) := by
                    simp only [encoded, canonical]
                  _ = (Tree.node (.leaf tag) term.toTree).code :=
                    cantorToBitCode_of_tree _
          · simp [matched] at classified

theorem lobUnaryTermAxiom_complete (tag : Nat)
    (formulaCode : Nat → Nat) (makeAxiom : Term → AxiomCode)
    (shape : ∀ term, (makeAxiom term).code =
      (Tree.node (.leaf tag) term.toTree).code)
    (formulaCorrect : ∀ term,
      formulaCode term.cantorCode =
        (makeAxiom term).formula.cantorCode + 1)
    (term : Term) :
    lobUnaryTermConclusion tag formulaCode (makeAxiom term).code =
      (makeAxiom term).formula.cantorCode + 1 := by
  rw [shape term, lobUnaryTermConclusion_complete, formulaCorrect]

theorem lobUnaryTermAxiom_sound (tag : Nat)
    (formulaCode : Nat → Nat) (makeAxiom : Term → AxiomCode)
    (shape : ∀ term, (makeAxiom term).code =
      (Tree.node (.leaf tag) term.toTree).code)
    (formulaCorrect : ∀ term,
      formulaCode term.cantorCode =
        (makeAxiom term).formula.cantorCode + 1)
    (input : Nat)
    (accepted : lobUnaryTermConclusion tag formulaCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobUnaryTermConclusion tag formulaCode input =
        axiomCode.formula.cantorCode + 1 := by
  obtain ⟨term, codeEq⟩ :=
    lobUnaryTermConclusion_certificate tag formulaCode input accepted
  have axiomCode : input = (makeAxiom term).code :=
    codeEq.trans (shape term).symm
  refine ⟨makeAxiom term, axiomCode, ?_⟩
  rw [axiomCode]
  exact lobUnaryTermAxiom_complete tag formulaCode makeAxiom
    shape formulaCorrect term

private theorem lobReflexiveCode_formula (term : Term) :
    cantorReflexiveCode term.cantorCode =
      (AxiomCode.equalityReflexive term).formula.cantorCode + 1 := by
  simpa [Term.cantorCode, cantorConclusionCode, Proof.conclusion] using
    (cantorReflexiveCode_correct term)

private theorem lobZeroNotSuccessorCode_formula (term : Term) :
    cantorZeroNotSuccessorCode term.cantorCode =
      (AxiomCode.zeroNotSuccessor term).formula.cantorCode + 1 := by
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorZeroNotSuccessorCode_correct term)

private theorem lobAdditionZeroCode_formula (term : Term) :
    cantorAdditionZeroCode term.cantorCode =
      (AxiomCode.additionZero term).formula.cantorCode + 1 := by
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorAdditionZeroCode_correct term)

private theorem lobMultiplicationZeroCode_formula (term : Term) :
    cantorMultiplicationZeroCode term.cantorCode =
      (AxiomCode.multiplicationZero term).formula.cantorCode + 1 := by
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorMultiplicationZeroCode_correct term)

theorem lobReflexiveLeaf_primrec :
    Primrec (lobUnaryTermConclusion 3 cantorReflexiveCode) :=
  lobUnaryTermConclusion_primrec 3 _ cantorReflexiveCode_primrec

theorem lobZeroNotSuccessorLeaf_primrec :
    Primrec (lobUnaryTermConclusion 6 cantorZeroNotSuccessorCode) :=
  lobUnaryTermConclusion_primrec 6 _ cantorZeroNotSuccessorCode_primrec

theorem lobAdditionZeroLeaf_primrec :
    Primrec (lobUnaryTermConclusion 8 cantorAdditionZeroCode) :=
  lobUnaryTermConclusion_primrec 8 _ cantorAdditionZeroCode_primrec

theorem lobMultiplicationZeroLeaf_primrec :
    Primrec (lobUnaryTermConclusion 10 cantorMultiplicationZeroCode) :=
  lobUnaryTermConclusion_primrec 10 _ cantorMultiplicationZeroCode_primrec

theorem lobReflexiveLeaf_sound (input : Nat)
    (accepted : lobUnaryTermConclusion 3 cantorReflexiveCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobUnaryTermConclusion 3 cantorReflexiveCode input =
        axiomCode.formula.cantorCode + 1 :=
  lobUnaryTermAxiom_sound 3 _ AxiomCode.equalityReflexive
    (fun _ => rfl) lobReflexiveCode_formula input accepted

theorem lobZeroNotSuccessorLeaf_sound (input : Nat)
    (accepted : lobUnaryTermConclusion 6 cantorZeroNotSuccessorCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobUnaryTermConclusion 6 cantorZeroNotSuccessorCode input =
        axiomCode.formula.cantorCode + 1 :=
  lobUnaryTermAxiom_sound 6 _ AxiomCode.zeroNotSuccessor
    (fun _ => rfl) lobZeroNotSuccessorCode_formula input accepted

theorem lobAdditionZeroLeaf_sound (input : Nat)
    (accepted : lobUnaryTermConclusion 8 cantorAdditionZeroCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobUnaryTermConclusion 8 cantorAdditionZeroCode input =
        axiomCode.formula.cantorCode + 1 :=
  lobUnaryTermAxiom_sound 8 _ AxiomCode.additionZero
    (fun _ => rfl) lobAdditionZeroCode_formula input accepted

theorem lobMultiplicationZeroLeaf_sound (input : Nat)
    (accepted : lobUnaryTermConclusion 10 cantorMultiplicationZeroCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobUnaryTermConclusion 10 cantorMultiplicationZeroCode input =
        axiomCode.formula.cantorCode + 1 :=
  lobUnaryTermAxiom_sound 10 _ AxiomCode.multiplicationZero
    (fun _ => rfl) lobMultiplicationZeroCode_formula input accepted

theorem lobReflexiveLeaf_complete (term : Term) :
    lobUnaryTermConclusion 3 cantorReflexiveCode
        (AxiomCode.equalityReflexive term).code =
      (AxiomCode.equalityReflexive term).formula.cantorCode + 1 :=
  lobUnaryTermAxiom_complete 3 _ AxiomCode.equalityReflexive
    (fun _ => rfl) lobReflexiveCode_formula term

theorem lobZeroNotSuccessorLeaf_complete (term : Term) :
    lobUnaryTermConclusion 6 cantorZeroNotSuccessorCode
        (AxiomCode.zeroNotSuccessor term).code =
      (AxiomCode.zeroNotSuccessor term).formula.cantorCode + 1 :=
  lobUnaryTermAxiom_complete 6 _ AxiomCode.zeroNotSuccessor
    (fun _ => rfl) lobZeroNotSuccessorCode_formula term

theorem lobAdditionZeroLeaf_complete (term : Term) :
    lobUnaryTermConclusion 8 cantorAdditionZeroCode
        (AxiomCode.additionZero term).code =
      (AxiomCode.additionZero term).formula.cantorCode + 1 :=
  lobUnaryTermAxiom_complete 8 _ AxiomCode.additionZero
    (fun _ => rfl) lobAdditionZeroCode_formula term

theorem lobMultiplicationZeroLeaf_complete (term : Term) :
    lobUnaryTermConclusion 10 cantorMultiplicationZeroCode
        (AxiomCode.multiplicationZero term).code =
      (AxiomCode.multiplicationZero term).formula.cantorCode + 1 :=
  lobUnaryTermAxiom_complete 10 _ AxiomCode.multiplicationZero
    (fun _ => rfl) lobMultiplicationZeroCode_formula term

def lobAxiomTag (input : Nat) : Nat :=
  cantorLeft (bitToCantorCode input / 2) / 2

theorem lobAxiomTag_primrec : Primrec lobAxiomTag := by
  have half : Primrec (fun input : Nat => bitToCantorCode input / 2) :=
    Primrec.nat_div.comp bitToCantorCode_primrec (Primrec.const 2)
  exact (Primrec.nat_div.comp (cantorLeft_primrec.comp half)
    (Primrec.const 2)).of_eq (fun _ => rfl)

theorem lobAxiomTag_code (tag : Nat) (body : Tree) :
    lobAxiomTag (Tree.node (.leaf tag) body).code = tag := by
  have converted : bitToCantorCode (Tree.node (.leaf tag) body).code =
      cantorTreeCode (.node (.leaf tag) body) :=
    bitToCantorCode_of_tree _
  have half : cantorTreeCode (.node (.leaf tag) body) / 2 =
      cantorPair (cantorTreeCode (.leaf tag)) (cantorTreeCode body) := by
    simp only [cantorTreeCode]
    omega
  unfold lobAxiomTag
  rw [converted, half, cantorLeft_pair]
  simp [cantorTreeCode]

def lobDirectUnaryTermResult (input : Nat) : Nat :=
  if lobAxiomTag input = 3 then
    lobUnaryTermConclusion 3 cantorReflexiveCode input
  else if lobAxiomTag input = 6 then
    lobUnaryTermConclusion 6 cantorZeroNotSuccessorCode input
  else if lobAxiomTag input = 8 then
    lobUnaryTermConclusion 8 cantorAdditionZeroCode input
  else if lobAxiomTag input = 10 then
    lobUnaryTermConclusion 10 cantorMultiplicationZeroCode input
  else 0

theorem lobDirectUnaryTermResult_primrec :
    Primrec lobDirectUnaryTermResult := by
  have checked (tag : Nat) : PrimrecPred
      (fun input : Nat => lobAxiomTag input = tag) :=
    Primrec.eq.comp lobAxiomTag_primrec (Primrec.const tag)
  exact (Primrec.ite (checked 3) lobReflexiveLeaf_primrec
    (Primrec.ite (checked 6) lobZeroNotSuccessorLeaf_primrec
      (Primrec.ite (checked 8) lobAdditionZeroLeaf_primrec
        (Primrec.ite (checked 10) lobMultiplicationZeroLeaf_primrec
          (Primrec.const 0))))).of_eq (fun _ => rfl)

theorem lobDirectUnaryTermResult_sound (input : Nat)
    (accepted : lobDirectUnaryTermResult input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobDirectUnaryTermResult input =
        axiomCode.formula.cantorCode + 1 := by
  by_cases isReflexive : lobAxiomTag input = 3
  · obtain ⟨axiomCode, same, result⟩ := lobReflexiveLeaf_sound input
      (by simpa [lobDirectUnaryTermResult, isReflexive] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectUnaryTermResult, isReflexive] using result⟩
  by_cases isZeroNotSuccessor : lobAxiomTag input = 6
  · obtain ⟨axiomCode, same, result⟩ := lobZeroNotSuccessorLeaf_sound input
      (by simpa [lobDirectUnaryTermResult, isReflexive,
        isZeroNotSuccessor] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectUnaryTermResult, isReflexive,
        isZeroNotSuccessor] using result⟩
  by_cases isAdditionZero : lobAxiomTag input = 8
  · obtain ⟨axiomCode, same, result⟩ := lobAdditionZeroLeaf_sound input
      (by simpa [lobDirectUnaryTermResult, isReflexive,
        isZeroNotSuccessor, isAdditionZero] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectUnaryTermResult, isReflexive,
        isZeroNotSuccessor, isAdditionZero] using result⟩
  by_cases isMultiplicationZero : lobAxiomTag input = 10
  · obtain ⟨axiomCode, same, result⟩ := lobMultiplicationZeroLeaf_sound input
      (by simpa [lobDirectUnaryTermResult, isReflexive,
        isZeroNotSuccessor, isAdditionZero, isMultiplicationZero] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectUnaryTermResult, isReflexive,
        isZeroNotSuccessor, isAdditionZero, isMultiplicationZero] using result⟩
  · exact False.elim (accepted (by simp [lobDirectUnaryTermResult,
      isReflexive, isZeroNotSuccessor, isAdditionZero,
      isMultiplicationZero]))

theorem lobDirectUnaryTermResult_complete
    (term : Term) :
    (lobDirectUnaryTermResult (AxiomCode.equalityReflexive term).code =
      (AxiomCode.equalityReflexive term).formula.cantorCode + 1) ∧
    (lobDirectUnaryTermResult (AxiomCode.zeroNotSuccessor term).code =
      (AxiomCode.zeroNotSuccessor term).formula.cantorCode + 1) ∧
    (lobDirectUnaryTermResult (AxiomCode.additionZero term).code =
      (AxiomCode.additionZero term).formula.cantorCode + 1) ∧
    (lobDirectUnaryTermResult (AxiomCode.multiplicationZero term).code =
      (AxiomCode.multiplicationZero term).formula.cantorCode + 1) := by
  have tagReflexive : lobAxiomTag
      (AxiomCode.equalityReflexive term).code = 3 :=
    lobAxiomTag_code 3 term.toTree
  have tagZeroNotSuccessor : lobAxiomTag
      (AxiomCode.zeroNotSuccessor term).code = 6 :=
    lobAxiomTag_code 6 term.toTree
  have tagAdditionZero : lobAxiomTag
      (AxiomCode.additionZero term).code = 8 :=
    lobAxiomTag_code 8 term.toTree
  have tagMultiplicationZero : lobAxiomTag
      (AxiomCode.multiplicationZero term).code = 10 :=
    lobAxiomTag_code 10 term.toTree
  constructor
  · simpa [lobDirectUnaryTermResult, tagReflexive] using
      lobReflexiveLeaf_complete term
  constructor
  · simpa [lobDirectUnaryTermResult, tagZeroNotSuccessor] using
      lobZeroNotSuccessorLeaf_complete term
  constructor
  · simpa [lobDirectUnaryTermResult, tagAdditionZero] using
      lobAdditionZeroLeaf_complete term
  · simpa [lobDirectUnaryTermResult, tagMultiplicationZero] using
      lobMultiplicationZeroLeaf_complete term

def lobBinaryTermConclusion (tag : Nat) (formulaCode : Nat → Nat → Nat)
    (input : Nat) : Nat :=
  let treeCode := bitToCantorCode input
  let bodyCode := cantorRight (treeCode / 2)
  if cantorBinaryAxiomValid tag cantorTermValid cantorTermValid treeCode then
    formulaCode (cantorLeft (bodyCode / 2)) (cantorRight (bodyCode / 2))
  else 0

theorem lobBinaryTermConclusion_primrec (tag : Nat)
    (formulaCode : Nat → Nat → Nat)
    (formulaPrimitive : Primrec₂ formulaCode) :
    Primrec (lobBinaryTermConclusion tag formulaCode) := by
  have checked : PrimrecPred (fun input : Nat =>
      cantorBinaryAxiomValid tag cantorTermValid cantorTermValid
        (bitToCantorCode input) = true) :=
    Primrec.eq.comp
      ((cantorBinaryAxiomValid_primrec tag _ _
        cantorTermValid_primrec cantorTermValid_primrec).comp
          bitToCantorCode_primrec)
      (Primrec.const true)
  have outerHalf : Primrec (fun input : Nat => bitToCantorCode input / 2) :=
    Primrec.nat_div.comp bitToCantorCode_primrec (Primrec.const 2)
  have body : Primrec (fun input : Nat =>
      cantorRight (bitToCantorCode input / 2)) :=
    cantorRight_primrec.comp outerHalf
  have innerHalf : Primrec (fun input : Nat =>
      cantorRight (bitToCantorCode input / 2) / 2) :=
    Primrec.nat_div.comp body (Primrec.const 2)
  have first : Primrec (fun input : Nat =>
      cantorLeft (cantorRight (bitToCantorCode input / 2) / 2)) :=
    cantorLeft_primrec.comp innerHalf
  have second : Primrec (fun input : Nat =>
      cantorRight (cantorRight (bitToCantorCode input / 2) / 2)) :=
    cantorRight_primrec.comp innerHalf
  exact (Primrec.ite checked (formulaPrimitive.comp first second)
    (Primrec.const 0)).of_eq (fun _ => rfl)

theorem lobBinaryTermConclusion_complete (tag : Nat)
    (formulaCode : Nat → Nat → Nat) (first second : Term) :
    lobBinaryTermConclusion tag formulaCode
        (Tree.node (.leaf tag)
          (.node first.toTree second.toTree)).code =
      formulaCode first.cantorCode second.cantorCode := by
  let body := Tree.node first.toTree second.toTree
  have converted : bitToCantorCode
      (Tree.node (.leaf tag) body).code =
        cantorTreeCode (.node (.leaf tag) body) :=
    bitToCantorCode_of_tree _
  have valid : cantorBinaryAxiomValid tag cantorTermValid cantorTermValid
      (cantorTreeCode (.node (.leaf tag) body)) = true := by
    rw [cantorBinaryAxiomValid_body]
    simp [body, cantorTermValid_correct, cantorTreeOf_code,
      Term.ofTree_toTree]
  have outerHalf : cantorTreeCode (.node (.leaf tag) body) / 2 =
      cantorPair (cantorTreeCode (.leaf tag)) (cantorTreeCode body) := by
    simp only [cantorTreeCode]
    omega
  have innerHalf : cantorTreeCode body / 2 =
      cantorPair (cantorTreeCode first.toTree)
        (cantorTreeCode second.toTree) := by
    simp only [body, cantorTreeCode]
    omega
  change lobBinaryTermConclusion tag formulaCode
    (Tree.node (.leaf tag) body).code = _
  simp only [lobBinaryTermConclusion, converted, valid, ite_true,
    outerHalf, cantorRight_pair, innerHalf, cantorLeft_pair]
  rfl

theorem lobBinaryTermConclusion_certificate (tag : Nat)
    (formulaCode : Nat → Nat → Nat) (input : Nat)
    (accepted : lobBinaryTermConclusion tag formulaCode input ≠ 0) :
    ∃ first second : Term,
      input = (Tree.node (.leaf tag)
        (.node first.toTree second.toTree)).code := by
  let tree := cantorTreeOf (bitToCantorCode input)
  have encoded : bitToCantorCode input = cantorTreeCode tree := by
    dsimp [tree]
    exact (cantorTreeCode_of _).symm
  have certified : cantorBinaryAxiomValid tag cantorTermValid cantorTermValid
      (cantorTreeCode tree) = true := by
    by_contra rejected
    have falseCheck : cantorBinaryAxiomValid tag cantorTermValid cantorTermValid
        (cantorTreeCode tree) = false := by
      cases check : cantorBinaryAxiomValid tag cantorTermValid cantorTermValid
          (cantorTreeCode tree) <;> simp_all
    exact accepted (by simp [lobBinaryTermConclusion, encoded, falseCheck])
  have bodyCorrect (body : Tree) :
      cantorNodeShape cantorTermValid cantorTermValid
          (cantorTreeCode body) =
        match body with
        | .leaf _ => false
        | .node first second =>
            (Term.ofTree first).isSome && (Term.ofTree second).isSome := by
    rw [cantorNodeShape_correct]
    cases body with
    | leaf _ => rfl
    | node first second =>
        simp only [cantorTermValid_correct, cantorTreeOf_code]
  have classified := cantorTaggedValid_correct
    (cantorNodeShape cantorTermValid cantorTermValid)
    (fun body => match body with
      | .leaf _ => false
      | .node first second =>
          (Term.ofTree first).isSome && (Term.ofTree second).isSome)
    bodyCorrect tag tree
  change cantorTaggedValid
    (cantorNodeShape cantorTermValid cantorTermValid) tag
      (cantorTreeCode tree) = true at certified
  rw [certified] at classified
  cases shape : tree with
  | leaf _ => simp [shape] at classified
  | node outer body =>
      rw [shape] at classified encoded
      cases outer with
      | node _ _ => simp at classified
      | leaf foundTag =>
          by_cases matched : foundTag = tag
          · subst foundTag
            simp at classified
            cases body with
            | leaf _ => simp at classified
            | node firstTree secondTree =>
                cases firstDecoded : Term.ofTree firstTree with
                | none => simp [firstDecoded] at classified
                | some first =>
                    cases secondDecoded : Term.ofTree secondTree with
                    | none => simp [secondDecoded] at classified
                    | some second =>
                        have firstCanonical : first.toTree = firstTree :=
                          Term.toTree_of_ofTree first firstTree firstDecoded
                        have secondCanonical : second.toTree = secondTree :=
                          Term.toTree_of_ofTree second secondTree secondDecoded
                        refine ⟨first, second, ?_⟩
                        calc
                          input = cantorToBitCode (bitToCantorCode input) :=
                            (bitToCantorCode_right_inverse input).symm
                          _ = cantorToBitCode (cantorTreeCode
                            (.node (.leaf tag)
                              (.node first.toTree second.toTree))) := by
                            simp only [encoded, firstCanonical,
                              secondCanonical]
                          _ = (Tree.node (.leaf tag)
                            (.node first.toTree second.toTree)).code :=
                            cantorToBitCode_of_tree _
          · simp [matched] at classified

theorem lobBinaryTermAxiom_complete (tag : Nat)
    (formulaCode : Nat → Nat → Nat)
    (makeAxiom : Term → Term → AxiomCode)
    (shape : ∀ first second, (makeAxiom first second).code =
      (Tree.node (.leaf tag)
        (.node first.toTree second.toTree)).code)
    (formulaCorrect : ∀ first second,
      formulaCode first.cantorCode second.cantorCode =
        (makeAxiom first second).formula.cantorCode + 1)
    (first second : Term) :
    lobBinaryTermConclusion tag formulaCode (makeAxiom first second).code =
      (makeAxiom first second).formula.cantorCode + 1 := by
  rw [shape first second, lobBinaryTermConclusion_complete, formulaCorrect]

theorem lobBinaryTermAxiom_sound (tag : Nat)
    (formulaCode : Nat → Nat → Nat)
    (makeAxiom : Term → Term → AxiomCode)
    (shape : ∀ first second, (makeAxiom first second).code =
      (Tree.node (.leaf tag)
        (.node first.toTree second.toTree)).code)
    (formulaCorrect : ∀ first second,
      formulaCode first.cantorCode second.cantorCode =
        (makeAxiom first second).formula.cantorCode + 1)
    (input : Nat)
    (accepted : lobBinaryTermConclusion tag formulaCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobBinaryTermConclusion tag formulaCode input =
        axiomCode.formula.cantorCode + 1 := by
  obtain ⟨first, second, codeEq⟩ :=
    lobBinaryTermConclusion_certificate tag formulaCode input accepted
  have axiomCode : input = (makeAxiom first second).code :=
    codeEq.trans (shape first second).symm
  refine ⟨makeAxiom first second, axiomCode, ?_⟩
  rw [axiomCode]
  exact lobBinaryTermAxiom_complete tag formulaCode makeAxiom
    shape formulaCorrect first second

private theorem lobSuccessorInjectiveCode_formula
    (first second : Term) :
    cantorSuccessorInjectiveCode first.cantorCode second.cantorCode =
      (AxiomCode.successorInjective first second).formula.cantorCode + 1 := by
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorSuccessorInjectiveCode_correct first second)

private theorem lobAdditionSuccessorCode_formula
    (first second : Term) :
    cantorAdditionSuccessorCode first.cantorCode second.cantorCode =
      (AxiomCode.additionSuccessor first second).formula.cantorCode + 1 := by
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorAdditionSuccessorCode_correct first second)

private theorem lobMultiplicationSuccessorCode_formula
    (first second : Term) :
    cantorMultiplicationSuccessorCode first.cantorCode second.cantorCode =
      (AxiomCode.multiplicationSuccessor first second).formula.cantorCode + 1 := by
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorMultiplicationSuccessorCode_correct first second)

theorem lobSuccessorInjectiveLeaf_primrec :
    Primrec (lobBinaryTermConclusion 7 cantorSuccessorInjectiveCode) :=
  lobBinaryTermConclusion_primrec 7 _ cantorSuccessorInjectiveCode_primrec

theorem lobAdditionSuccessorLeaf_primrec :
    Primrec (lobBinaryTermConclusion 9 cantorAdditionSuccessorCode) :=
  lobBinaryTermConclusion_primrec 9 _ cantorAdditionSuccessorCode_primrec

theorem lobMultiplicationSuccessorLeaf_primrec :
    Primrec (lobBinaryTermConclusion 11 cantorMultiplicationSuccessorCode) :=
  lobBinaryTermConclusion_primrec 11 _ cantorMultiplicationSuccessorCode_primrec

theorem lobSuccessorInjectiveLeaf_sound (input : Nat)
    (accepted : lobBinaryTermConclusion 7
      cantorSuccessorInjectiveCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobBinaryTermConclusion 7 cantorSuccessorInjectiveCode input =
        axiomCode.formula.cantorCode + 1 :=
  lobBinaryTermAxiom_sound 7 _ AxiomCode.successorInjective
    (fun _ _ => rfl) lobSuccessorInjectiveCode_formula input accepted

theorem lobAdditionSuccessorLeaf_sound (input : Nat)
    (accepted : lobBinaryTermConclusion 9
      cantorAdditionSuccessorCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobBinaryTermConclusion 9 cantorAdditionSuccessorCode input =
        axiomCode.formula.cantorCode + 1 :=
  lobBinaryTermAxiom_sound 9 _ AxiomCode.additionSuccessor
    (fun _ _ => rfl) lobAdditionSuccessorCode_formula input accepted

theorem lobMultiplicationSuccessorLeaf_sound (input : Nat)
    (accepted : lobBinaryTermConclusion 11
      cantorMultiplicationSuccessorCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobBinaryTermConclusion 11 cantorMultiplicationSuccessorCode input =
        axiomCode.formula.cantorCode + 1 :=
  lobBinaryTermAxiom_sound 11 _ AxiomCode.multiplicationSuccessor
    (fun _ _ => rfl) lobMultiplicationSuccessorCode_formula input accepted

theorem lobSuccessorInjectiveLeaf_complete (first second : Term) :
    lobBinaryTermConclusion 7 cantorSuccessorInjectiveCode
        (AxiomCode.successorInjective first second).code =
      (AxiomCode.successorInjective first second).formula.cantorCode + 1 :=
  lobBinaryTermAxiom_complete 7 _ AxiomCode.successorInjective
    (fun _ _ => rfl) lobSuccessorInjectiveCode_formula first second

theorem lobAdditionSuccessorLeaf_complete (first second : Term) :
    lobBinaryTermConclusion 9 cantorAdditionSuccessorCode
        (AxiomCode.additionSuccessor first second).code =
      (AxiomCode.additionSuccessor first second).formula.cantorCode + 1 :=
  lobBinaryTermAxiom_complete 9 _ AxiomCode.additionSuccessor
    (fun _ _ => rfl) lobAdditionSuccessorCode_formula first second

theorem lobMultiplicationSuccessorLeaf_complete (first second : Term) :
    lobBinaryTermConclusion 11 cantorMultiplicationSuccessorCode
        (AxiomCode.multiplicationSuccessor first second).code =
      (AxiomCode.multiplicationSuccessor first second).formula.cantorCode + 1 :=
  lobBinaryTermAxiom_complete 11 _ AxiomCode.multiplicationSuccessor
    (fun _ _ => rfl) lobMultiplicationSuccessorCode_formula first second

def lobDirectTermResult (input : Nat) : Nat :=
  if lobAxiomTag input = 7 then
    lobBinaryTermConclusion 7 cantorSuccessorInjectiveCode input
  else if lobAxiomTag input = 9 then
    lobBinaryTermConclusion 9 cantorAdditionSuccessorCode input
  else if lobAxiomTag input = 11 then
    lobBinaryTermConclusion 11 cantorMultiplicationSuccessorCode input
  else lobDirectUnaryTermResult input

theorem lobDirectTermResult_primrec : Primrec lobDirectTermResult := by
  have checked (tag : Nat) : PrimrecPred
      (fun input : Nat => lobAxiomTag input = tag) :=
    Primrec.eq.comp lobAxiomTag_primrec (Primrec.const tag)
  exact (Primrec.ite (checked 7) lobSuccessorInjectiveLeaf_primrec
    (Primrec.ite (checked 9) lobAdditionSuccessorLeaf_primrec
      (Primrec.ite (checked 11) lobMultiplicationSuccessorLeaf_primrec
        lobDirectUnaryTermResult_primrec))).of_eq (fun _ => rfl)

theorem lobDirectTermResult_sound (input : Nat)
    (accepted : lobDirectTermResult input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobDirectTermResult input = axiomCode.formula.cantorCode + 1 := by
  by_cases isInjective : lobAxiomTag input = 7
  · obtain ⟨axiomCode, same, result⟩ := lobSuccessorInjectiveLeaf_sound input
      (by simpa [lobDirectTermResult, isInjective] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectTermResult, isInjective] using result⟩
  by_cases isAddition : lobAxiomTag input = 9
  · obtain ⟨axiomCode, same, result⟩ := lobAdditionSuccessorLeaf_sound input
      (by simpa [lobDirectTermResult, isInjective, isAddition] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectTermResult, isInjective, isAddition] using result⟩
  by_cases isMultiplication : lobAxiomTag input = 11
  · obtain ⟨axiomCode, same, result⟩ := lobMultiplicationSuccessorLeaf_sound input
      (by simpa [lobDirectTermResult, isInjective, isAddition,
        isMultiplication] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectTermResult, isInjective, isAddition,
        isMultiplication] using result⟩
  · obtain ⟨axiomCode, same, result⟩ := lobDirectUnaryTermResult_sound input
      (by simpa [lobDirectTermResult, isInjective, isAddition,
        isMultiplication] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectTermResult, isInjective, isAddition,
        isMultiplication] using result⟩

theorem lobDirectTermResult_unary_complete (tag : Nat)
    (input formulaCode : Nat) (notInjective : tag ≠ 7)
    (notAddition : tag ≠ 9) (notMultiplication : tag ≠ 11)
    (matching : lobAxiomTag input = tag)
    (complete : lobDirectUnaryTermResult input = formulaCode) :
    lobDirectTermResult input = formulaCode := by
  simp [lobDirectTermResult, matching, notInjective,
    notAddition, notMultiplication, complete]

theorem lobDirectTermResult_injective_complete (first second : Term) :
    lobDirectTermResult (AxiomCode.successorInjective first second).code =
      (AxiomCode.successorInjective first second).formula.cantorCode + 1 := by
  have tag : lobAxiomTag (AxiomCode.successorInjective first second).code = 7 :=
    lobAxiomTag_code 7 (.node first.toTree second.toTree)
  simpa [lobDirectTermResult, tag] using
    lobSuccessorInjectiveLeaf_complete first second

theorem lobDirectTermResult_addition_complete (first second : Term) :
    lobDirectTermResult (AxiomCode.additionSuccessor first second).code =
      (AxiomCode.additionSuccessor first second).formula.cantorCode + 1 := by
  have tag : lobAxiomTag (AxiomCode.additionSuccessor first second).code = 9 :=
    lobAxiomTag_code 9 (.node first.toTree second.toTree)
  simpa [lobDirectTermResult, tag] using
    lobAdditionSuccessorLeaf_complete first second

theorem lobDirectTermResult_multiplication_complete (first second : Term) :
    lobDirectTermResult (AxiomCode.multiplicationSuccessor first second).code =
      (AxiomCode.multiplicationSuccessor first second).formula.cantorCode + 1 := by
  have tag : lobAxiomTag (AxiomCode.multiplicationSuccessor first second).code = 11 :=
    lobAxiomTag_code 11 (.node first.toTree second.toTree)
  simpa [lobDirectTermResult, tag] using
    lobMultiplicationSuccessorLeaf_complete first second

def lobUnaryBodyConclusion (tag : Nat) (bodyValid : Nat → Bool)
    (formulaCode : Nat → Nat) (input : Nat) : Nat :=
  let treeCode := bitToCantorCode input
  if cantorTaggedValid bodyValid tag treeCode then
    formulaCode (cantorRight (treeCode / 2))
  else 0

theorem lobUnaryBodyConclusion_primrec (tag : Nat)
    (bodyValid : Nat → Bool) (bodyPrimitive : Primrec bodyValid)
    (formulaCode : Nat → Nat) (formulaPrimitive : Primrec formulaCode) :
    Primrec (lobUnaryBodyConclusion tag bodyValid formulaCode) := by
  have checked : PrimrecPred (fun input : Nat =>
      cantorTaggedValid bodyValid tag (bitToCantorCode input) = true) :=
    Primrec.eq.comp
      ((cantorTaggedValid_primrec bodyValid bodyPrimitive).comp
        (Primrec.const tag) bitToCantorCode_primrec)
      (Primrec.const true)
  have body : Primrec (fun input : Nat =>
      cantorRight (bitToCantorCode input / 2)) :=
    cantorRight_primrec.comp
      (Primrec.nat_div.comp bitToCantorCode_primrec (Primrec.const 2))
  exact (Primrec.ite checked (formulaPrimitive.comp body)
    (Primrec.const 0)).of_eq (fun _ => rfl)

theorem lobUnaryBodyConclusion_complete (tag : Nat)
    (bodyValid : Nat → Bool) (formulaCode : Nat → Nat)
    (body : Tree) (valid : bodyValid (cantorTreeCode body) = true) :
    lobUnaryBodyConclusion tag bodyValid formulaCode
        (Tree.node (.leaf tag) body).code =
      formulaCode (cantorTreeCode body) := by
  have converted : bitToCantorCode (Tree.node (.leaf tag) body).code =
      cantorTreeCode (.node (.leaf tag) body) := bitToCantorCode_of_tree _
  have checked : cantorTaggedValid bodyValid tag
      (cantorTreeCode (.node (.leaf tag) body)) = true := by
    rw [cantorTaggedValid_correct bodyValid
      (fun tree => bodyValid (cantorTreeCode tree)) (fun _ => rfl) tag _]
    simpa using valid
  have half : cantorTreeCode (.node (.leaf tag) body) / 2 =
      cantorPair (cantorTreeCode (.leaf tag)) (cantorTreeCode body) := by
    simp only [cantorTreeCode]
    omega
  simp only [lobUnaryBodyConclusion, converted, checked, ite_true,
    half, cantorRight_pair]

theorem lobUnaryBodyConclusion_certificate (tag : Nat)
    (bodyValid : Nat → Bool) (formulaCode : Nat → Nat) (input : Nat)
    (accepted : lobUnaryBodyConclusion tag bodyValid formulaCode input ≠ 0) :
    ∃ body : Tree,
      input = (Tree.node (.leaf tag) body).code ∧
      bodyValid (cantorTreeCode body) = true := by
  have certified : cantorTaggedValid bodyValid tag
      (bitToCantorCode input) = true := by
    by_contra rejected
    have falseCheck : cantorTaggedValid bodyValid tag
        (bitToCantorCode input) = false := by
      cases check : cantorTaggedValid bodyValid tag
          (bitToCantorCode input) <;> simp_all
    exact accepted (by simp [lobUnaryBodyConclusion, falseCheck])
  exact lobTaggedBody_certificate tag bodyValid input certified

theorem lobDoubleNegationLeaf_primrec :
    Primrec (lobUnaryBodyConclusion 2 cantorFormulaValid
      cantorDoubleNegationCode) :=
  lobUnaryBodyConclusion_primrec 2 _ cantorFormulaValid_primrec
    _ cantorDoubleNegationCode_primrec

theorem lobPrimitiveSuccessorLeaf_primrec :
    Primrec (lobUnaryBodyConclusion 13 cantorTermArgsValid
      cantorPrimitiveSuccessorCode) :=
  lobUnaryBodyConclusion_primrec 13 _ cantorTermArgsValid_primrec
    _ cantorPrimitiveSuccessorCode_primrec

theorem lobDoubleNegationLeaf_complete (formula : Formula) :
    lobUnaryBodyConclusion 2 cantorFormulaValid cantorDoubleNegationCode
        (AxiomCode.doubleNegation formula).code =
      (AxiomCode.doubleNegation formula).formula.cantorCode + 1 := by
  have valid : cantorFormulaValid (cantorTreeCode formula.toTree) = true := by
    simp [cantorFormulaValid_correct, cantorTreeOf_code,
      Formula.ofTree_toTree]
  change lobUnaryBodyConclusion 2 cantorFormulaValid
      cantorDoubleNegationCode (Tree.node (.leaf 2) formula.toTree).code = _
  rw [lobUnaryBodyConclusion_complete 2 _ _ formula.toTree valid]
  have treeEq : Kafes.Sayi.Coded.toTree formula = formula.toTree := rfl
  have encoded : cantorTreeCode formula.toTree = formula.cantorCode := by
    simp [Formula.cantorCode, cantorEncode, treeEq]
  rw [encoded]
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorDoubleNegationCode_correct formula)

theorem lobPrimitiveSuccessorLeaf_complete (arguments : TermArgs) :
    lobUnaryBodyConclusion 13 cantorTermArgsValid cantorPrimitiveSuccessorCode
        (AxiomCode.primitiveSuccessor arguments).code =
      (AxiomCode.primitiveSuccessor arguments).formula.cantorCode + 1 := by
  have valid : cantorTermArgsValid (cantorTreeCode arguments.toTree) = true := by
    simp [cantorTermArgsValid_correct, cantorTreeOf_code,
      TermArgs.ofTree_toTree]
  change lobUnaryBodyConclusion 13 cantorTermArgsValid
      cantorPrimitiveSuccessorCode
        (Tree.node (.leaf 13) arguments.toTree).code = _
  rw [lobUnaryBodyConclusion_complete 13 _ _ arguments.toTree valid]
  have treeEq : Kafes.Sayi.Coded.toTree arguments = arguments.toTree := rfl
  have encoded : cantorTreeCode arguments.toTree = cantorEncode arguments := by
    simp [cantorEncode, treeEq]
  rw [encoded]
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorPrimitiveSuccessorCode_correct arguments)

theorem lobDoubleNegationLeaf_sound (input : Nat)
    (accepted : lobUnaryBodyConclusion 2 cantorFormulaValid
      cantorDoubleNegationCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobUnaryBodyConclusion 2 cantorFormulaValid
        cantorDoubleNegationCode input =
          axiomCode.formula.cantorCode + 1 := by
  obtain ⟨body, inputEq, valid⟩ :=
    lobUnaryBodyConclusion_certificate 2 cantorFormulaValid
      cantorDoubleNegationCode input accepted
  have decodedValid : (Formula.ofTree body).isSome = true := by
    simpa only [cantorFormulaValid_correct, cantorTreeOf_code] using valid
  cases decoded : Formula.ofTree body with
  | none => simp [decoded] at decodedValid
  | some formula =>
      have canonical : formula.toTree = body :=
        Formula.toTree_of_ofTree formula body decoded
      have codeEq : input = (AxiomCode.doubleNegation formula).code := by
        calc
          input = (Tree.node (.leaf 2) body).code := inputEq
          _ = (Tree.node (.leaf 2) formula.toTree).code := by rw [canonical]
          _ = (AxiomCode.doubleNegation formula).code := rfl
      exact ⟨_, codeEq, by rw [codeEq]; exact lobDoubleNegationLeaf_complete formula⟩

theorem lobPrimitiveSuccessorLeaf_sound (input : Nat)
    (accepted : lobUnaryBodyConclusion 13 cantorTermArgsValid
      cantorPrimitiveSuccessorCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobUnaryBodyConclusion 13 cantorTermArgsValid
        cantorPrimitiveSuccessorCode input =
          axiomCode.formula.cantorCode + 1 := by
  obtain ⟨body, inputEq, valid⟩ :=
    lobUnaryBodyConclusion_certificate 13 cantorTermArgsValid
      cantorPrimitiveSuccessorCode input accepted
  have decodedValid : (TermArgs.ofTree body).isSome = true := by
    simpa only [cantorTermArgsValid_correct, cantorTreeOf_code] using valid
  cases decoded : TermArgs.ofTree body with
  | none => simp [decoded] at decodedValid
  | some arguments =>
      have canonical : arguments.toTree = body :=
        TermArgs.toTree_of_ofTree arguments body decoded
      have codeEq : input = (AxiomCode.primitiveSuccessor arguments).code := by
        calc
          input = (Tree.node (.leaf 13) body).code := inputEq
          _ = (Tree.node (.leaf 13) arguments.toTree).code := by rw [canonical]
          _ = (AxiomCode.primitiveSuccessor arguments).code := rfl
      exact ⟨_, codeEq,
        by rw [codeEq]; exact lobPrimitiveSuccessorLeaf_complete arguments⟩

def lobDirectUnaryResult (input : Nat) : Nat :=
  if lobAxiomTag input = 2 then
    lobUnaryBodyConclusion 2 cantorFormulaValid cantorDoubleNegationCode input
  else if lobAxiomTag input = 13 then
    lobUnaryBodyConclusion 13 cantorTermArgsValid
      cantorPrimitiveSuccessorCode input
  else lobDirectTermResult input

theorem lobDirectUnaryResult_primrec : Primrec lobDirectUnaryResult := by
  have checked (tag : Nat) : PrimrecPred
      (fun input : Nat => lobAxiomTag input = tag) :=
    Primrec.eq.comp lobAxiomTag_primrec (Primrec.const tag)
  exact (Primrec.ite (checked 2) lobDoubleNegationLeaf_primrec
    (Primrec.ite (checked 13) lobPrimitiveSuccessorLeaf_primrec
      lobDirectTermResult_primrec)).of_eq (fun _ => rfl)

theorem lobDirectUnaryResult_sound (input : Nat)
    (accepted : lobDirectUnaryResult input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobDirectUnaryResult input = axiomCode.formula.cantorCode + 1 := by
  by_cases isDoubleNegation : lobAxiomTag input = 2
  · obtain ⟨axiomCode, same, result⟩ := lobDoubleNegationLeaf_sound input
      (by simpa [lobDirectUnaryResult, isDoubleNegation] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectUnaryResult, isDoubleNegation] using result⟩
  by_cases isPrimitiveSuccessor : lobAxiomTag input = 13
  · obtain ⟨axiomCode, same, result⟩ := lobPrimitiveSuccessorLeaf_sound input
      (by simpa [lobDirectUnaryResult, isDoubleNegation,
        isPrimitiveSuccessor] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectUnaryResult, isDoubleNegation,
        isPrimitiveSuccessor] using result⟩
  · obtain ⟨axiomCode, same, result⟩ := lobDirectTermResult_sound input
      (by simpa [lobDirectUnaryResult, isDoubleNegation,
        isPrimitiveSuccessor] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectUnaryResult, isDoubleNegation,
        isPrimitiveSuccessor] using result⟩

theorem lobDirectUnaryResult_doubleNegation_complete (formula : Formula) :
    lobDirectUnaryResult (AxiomCode.doubleNegation formula).code =
      (AxiomCode.doubleNegation formula).formula.cantorCode + 1 := by
  have tag : lobAxiomTag (AxiomCode.doubleNegation formula).code = 2 :=
    lobAxiomTag_code 2 formula.toTree
  simpa [lobDirectUnaryResult, tag] using
    lobDoubleNegationLeaf_complete formula

theorem lobDirectUnaryResult_primitiveSuccessor_complete
    (arguments : TermArgs) :
    lobDirectUnaryResult (AxiomCode.primitiveSuccessor arguments).code =
      (AxiomCode.primitiveSuccessor arguments).formula.cantorCode + 1 := by
  have tag : lobAxiomTag (AxiomCode.primitiveSuccessor arguments).code = 13 :=
    lobAxiomTag_code 13 arguments.toTree
  simpa [lobDirectUnaryResult, tag] using
    lobPrimitiveSuccessorLeaf_complete arguments

theorem lobDirectUnaryResult_term_complete (tag input formulaCode : Nat)
    (notDoubleNegation : tag ≠ 2)
    (notPrimitiveSuccessor : tag ≠ 13)
    (matching : lobAxiomTag input = tag)
    (complete : lobDirectTermResult input = formulaCode) :
    lobDirectUnaryResult input = formulaCode := by
  simp [lobDirectUnaryResult, matching, notDoubleNegation,
    notPrimitiveSuccessor, complete]

def lobBinaryBodyConclusion (tag : Nat)
    (firstValid secondValid : Nat → Bool)
    (formulaCode : Nat → Nat → Nat) (input : Nat) : Nat :=
  let treeCode := bitToCantorCode input
  let bodyCode := cantorRight (treeCode / 2)
  if cantorBinaryAxiomValid tag firstValid secondValid treeCode then
    formulaCode (cantorLeft (bodyCode / 2)) (cantorRight (bodyCode / 2))
  else 0

theorem lobBinaryBodyConclusion_primrec (tag : Nat)
    (firstValid secondValid : Nat → Bool)
    (firstPrimitive : Primrec firstValid)
    (secondPrimitive : Primrec secondValid)
    (formulaCode : Nat → Nat → Nat)
    (formulaPrimitive : Primrec₂ formulaCode) :
    Primrec (lobBinaryBodyConclusion tag firstValid secondValid formulaCode) := by
  have checked : PrimrecPred (fun input : Nat =>
      cantorBinaryAxiomValid tag firstValid secondValid
        (bitToCantorCode input) = true) :=
    Primrec.eq.comp
      ((cantorBinaryAxiomValid_primrec tag _ _ firstPrimitive
        secondPrimitive).comp bitToCantorCode_primrec)
      (Primrec.const true)
  have outerHalf : Primrec (fun input : Nat => bitToCantorCode input / 2) :=
    Primrec.nat_div.comp bitToCantorCode_primrec (Primrec.const 2)
  have body : Primrec (fun input : Nat =>
      cantorRight (bitToCantorCode input / 2)) :=
    cantorRight_primrec.comp outerHalf
  have innerHalf : Primrec (fun input : Nat =>
      cantorRight (bitToCantorCode input / 2) / 2) :=
    Primrec.nat_div.comp body (Primrec.const 2)
  have first : Primrec (fun input : Nat =>
      cantorLeft (cantorRight (bitToCantorCode input / 2) / 2)) :=
    cantorLeft_primrec.comp innerHalf
  have second : Primrec (fun input : Nat =>
      cantorRight (cantorRight (bitToCantorCode input / 2) / 2)) :=
    cantorRight_primrec.comp innerHalf
  exact (Primrec.ite checked (formulaPrimitive.comp first second)
    (Primrec.const 0)).of_eq (fun _ => rfl)

theorem lobBinaryBodyConclusion_complete (tag : Nat)
    (firstValid secondValid : Nat → Bool)
    (formulaCode : Nat → Nat → Nat)
    (first second : Tree)
    (validFirst : firstValid (cantorTreeCode first) = true)
    (validSecond : secondValid (cantorTreeCode second) = true) :
    lobBinaryBodyConclusion tag firstValid secondValid formulaCode
        (Tree.node (.leaf tag) (.node first second)).code =
      formulaCode (cantorTreeCode first) (cantorTreeCode second) := by
  let body := Tree.node first second
  have converted : bitToCantorCode (Tree.node (.leaf tag) body).code =
      cantorTreeCode (.node (.leaf tag) body) := bitToCantorCode_of_tree _
  have valid : cantorBinaryAxiomValid tag firstValid secondValid
      (cantorTreeCode (.node (.leaf tag) body)) = true := by
    rw [cantorBinaryAxiomValid_body]
    simp [body, validFirst, validSecond]
  have outerHalf : cantorTreeCode (.node (.leaf tag) body) / 2 =
      cantorPair (cantorTreeCode (.leaf tag)) (cantorTreeCode body) := by
    simp only [cantorTreeCode]
    omega
  have innerHalf : cantorTreeCode body / 2 =
      cantorPair (cantorTreeCode first) (cantorTreeCode second) := by
    simp only [body, cantorTreeCode]
    omega
  change lobBinaryBodyConclusion tag firstValid secondValid formulaCode
    (Tree.node (.leaf tag) body).code = _
  simp only [lobBinaryBodyConclusion, converted, valid, ite_true,
    outerHalf, cantorRight_pair, innerHalf, cantorLeft_pair]

theorem lobBinaryBodyConclusion_certificate (tag : Nat)
    (firstValid secondValid : Nat → Bool)
    (formulaCode : Nat → Nat → Nat) (input : Nat)
    (accepted : lobBinaryBodyConclusion tag firstValid secondValid
      formulaCode input ≠ 0) :
    ∃ first second : Tree,
      input = (Tree.node (.leaf tag) (.node first second)).code ∧
      firstValid (cantorTreeCode first) = true ∧
      secondValid (cantorTreeCode second) = true := by
  have checked : cantorBinaryAxiomValid tag firstValid secondValid
      (bitToCantorCode input) = true := by
    by_contra rejected
    have falseCheck : cantorBinaryAxiomValid tag firstValid secondValid
        (bitToCantorCode input) = false := by
      cases check : cantorBinaryAxiomValid tag firstValid secondValid
          (bitToCantorCode input) <;> simp_all
    exact accepted (by simp [lobBinaryBodyConclusion, falseCheck])
  obtain ⟨body, inputEq, valid⟩ := lobTaggedBody_certificate tag
    (cantorNodeShape firstValid secondValid) input checked
  cases body with
  | leaf _ => simp [cantorNodeShape_correct] at valid
  | node first second =>
      rw [cantorNodeShape_correct] at valid
      obtain ⟨validFirst, validSecond⟩ := Bool.and_eq_true_iff.mp valid
      exact ⟨first, second, inputEq, validFirst, validSecond⟩

theorem lobFormulaTreeCode (formula : Formula) :
    cantorTreeCode formula.toTree = formula.cantorCode := by
  have treeEq : Kafes.Sayi.Coded.toTree formula = formula.toTree := rfl
  simp [Formula.cantorCode, cantorEncode, treeEq]

theorem lobBinaryFormulaAxiom_complete (tag : Nat)
    (formulaCode : Nat → Nat → Nat)
    (makeAxiom : Formula → Formula → AxiomCode)
    (shape : ∀ first second, (makeAxiom first second).code =
      (Tree.node (.leaf tag)
        (.node first.toTree second.toTree)).code)
    (formulaCorrect : ∀ first second,
      formulaCode first.cantorCode second.cantorCode =
        (makeAxiom first second).formula.cantorCode + 1)
    (first second : Formula) :
    lobBinaryBodyConclusion tag cantorFormulaValid cantorFormulaValid
        formulaCode (makeAxiom first second).code =
      (makeAxiom first second).formula.cantorCode + 1 := by
  have firstValid : cantorFormulaValid (cantorTreeCode first.toTree) = true := by
    simp [cantorFormulaValid_correct, cantorTreeOf_code,
      Formula.ofTree_toTree]
  have secondValid : cantorFormulaValid (cantorTreeCode second.toTree) = true := by
    simp [cantorFormulaValid_correct, cantorTreeOf_code,
      Formula.ofTree_toTree]
  rw [shape first second,
    lobBinaryBodyConclusion_complete tag _ _ formulaCode
      first.toTree second.toTree firstValid secondValid,
    lobFormulaTreeCode first, lobFormulaTreeCode second]
  exact formulaCorrect first second

theorem lobBinaryFormulaAxiom_sound (tag : Nat)
    (formulaCode : Nat → Nat → Nat)
    (makeAxiom : Formula → Formula → AxiomCode)
    (shape : ∀ first second, (makeAxiom first second).code =
      (Tree.node (.leaf tag)
        (.node first.toTree second.toTree)).code)
    (formulaCorrect : ∀ first second,
      formulaCode first.cantorCode second.cantorCode =
        (makeAxiom first second).formula.cantorCode + 1)
    (input : Nat)
    (accepted : lobBinaryBodyConclusion tag cantorFormulaValid
      cantorFormulaValid formulaCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobBinaryBodyConclusion tag cantorFormulaValid
        cantorFormulaValid formulaCode input =
          axiomCode.formula.cantorCode + 1 := by
  obtain ⟨firstTree, secondTree, inputEq, firstValid, secondValid⟩ :=
    lobBinaryBodyConclusion_certificate tag cantorFormulaValid
      cantorFormulaValid formulaCode input accepted
  have decodedFirst : (Formula.ofTree firstTree).isSome = true := by
    simpa only [cantorFormulaValid_correct, cantorTreeOf_code] using firstValid
  have decodedSecond : (Formula.ofTree secondTree).isSome = true := by
    simpa only [cantorFormulaValid_correct, cantorTreeOf_code] using secondValid
  cases firstDecode : Formula.ofTree firstTree with
  | none => simp [firstDecode] at decodedFirst
  | some first =>
      cases secondDecode : Formula.ofTree secondTree with
      | none => simp [secondDecode] at decodedSecond
      | some second =>
          have firstTreeEq : first.toTree = firstTree :=
            Formula.toTree_of_ofTree first firstTree firstDecode
          have secondTreeEq : second.toTree = secondTree :=
            Formula.toTree_of_ofTree second secondTree secondDecode
          have axiomCode : input = (makeAxiom first second).code := by
            calc
              input = (Tree.node (.leaf tag)
                (.node firstTree secondTree)).code := inputEq
              _ = (Tree.node (.leaf tag)
                (.node first.toTree second.toTree)).code := by
                  rw [firstTreeEq, secondTreeEq]
              _ = (makeAxiom first second).code := (shape first second).symm
          refine ⟨makeAxiom first second, axiomCode, ?_⟩
          rw [axiomCode]
          exact lobBinaryFormulaAxiom_complete tag formulaCode makeAxiom
            shape formulaCorrect first second

private theorem lobWeakenCode_formula (first second : Formula) :
    cantorWeakenCode first.cantorCode second.cantorCode =
      (AxiomCode.weaken first second).formula.cantorCode + 1 := by
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorWeakenCode_correct first second)

private theorem lobUniversalDistributeCode_formula
    (first second : Formula) :
    cantorUniversalDistributeCode first.cantorCode second.cantorCode =
      (AxiomCode.universalDistribute first second).formula.cantorCode + 1 := by
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorUniversalDistributeCode_correct first second)

theorem lobWeakenLeaf_primrec :
    Primrec (lobBinaryBodyConclusion 0 cantorFormulaValid
      cantorFormulaValid cantorWeakenCode) :=
  lobBinaryBodyConclusion_primrec 0 _ _ cantorFormulaValid_primrec
    cantorFormulaValid_primrec _ cantorWeakenCode_primrec

theorem lobUniversalDistributeLeaf_primrec :
    Primrec (lobBinaryBodyConclusion 19 cantorFormulaValid
      cantorFormulaValid cantorUniversalDistributeCode) :=
  lobBinaryBodyConclusion_primrec 19 _ _ cantorFormulaValid_primrec
    cantorFormulaValid_primrec _ cantorUniversalDistributeCode_primrec

theorem lobWeakenLeaf_complete (first second : Formula) :
    lobBinaryBodyConclusion 0 cantorFormulaValid cantorFormulaValid
        cantorWeakenCode (AxiomCode.weaken first second).code =
      (AxiomCode.weaken first second).formula.cantorCode + 1 :=
  lobBinaryFormulaAxiom_complete 0 _ AxiomCode.weaken
    (fun _ _ => rfl) lobWeakenCode_formula first second

theorem lobUniversalDistributeLeaf_complete (first second : Formula) :
    lobBinaryBodyConclusion 19 cantorFormulaValid cantorFormulaValid
        cantorUniversalDistributeCode
        (AxiomCode.universalDistribute first second).code =
      (AxiomCode.universalDistribute first second).formula.cantorCode + 1 :=
  lobBinaryFormulaAxiom_complete 19 _ AxiomCode.universalDistribute
    (fun _ _ => rfl) lobUniversalDistributeCode_formula first second

theorem lobWeakenLeaf_sound (input : Nat)
    (accepted : lobBinaryBodyConclusion 0 cantorFormulaValid
      cantorFormulaValid cantorWeakenCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobBinaryBodyConclusion 0 cantorFormulaValid
        cantorFormulaValid cantorWeakenCode input =
          axiomCode.formula.cantorCode + 1 :=
  lobBinaryFormulaAxiom_sound 0 _ AxiomCode.weaken
    (fun _ _ => rfl) lobWeakenCode_formula input accepted

theorem lobUniversalDistributeLeaf_sound (input : Nat)
    (accepted : lobBinaryBodyConclusion 19 cantorFormulaValid
      cantorFormulaValid cantorUniversalDistributeCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobBinaryBodyConclusion 19 cantorFormulaValid
        cantorFormulaValid cantorUniversalDistributeCode input =
          axiomCode.formula.cantorCode + 1 :=
  lobBinaryFormulaAxiom_sound 19 _ AxiomCode.universalDistribute
    (fun _ _ => rfl) lobUniversalDistributeCode_formula input accepted

def lobPrimitiveZeroFormula (first second : Nat) : Nat :=
  cantorPrimitiveZeroCode (first / 2) second

theorem lobPrimitiveZeroFormula_primrec :
    Primrec₂ lobPrimitiveZeroFormula := by
  have arity : Primrec (fun input : Nat × Nat => input.1 / 2) :=
    Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
  exact (cantorPrimitiveZeroCode_primrec.comp arity Primrec.snd).to₂.of_eq
    (fun _ _ => rfl)

theorem lobPrimitiveZeroLeaf_primrec :
    Primrec (lobBinaryBodyConclusion 12 cantorLeafShape
      cantorTermArgsValid lobPrimitiveZeroFormula) :=
  lobBinaryBodyConclusion_primrec 12 _ _ cantorLeafShape_primrec
    cantorTermArgsValid_primrec _ lobPrimitiveZeroFormula_primrec

theorem lobPrimitiveZeroLeaf_complete (arity : Nat)
    (arguments : TermArgs) :
    lobBinaryBodyConclusion 12 cantorLeafShape cantorTermArgsValid
        lobPrimitiveZeroFormula
        (AxiomCode.primitiveZero arity arguments).code =
      (AxiomCode.primitiveZero arity arguments).formula.cantorCode + 1 := by
  have firstValid : cantorLeafShape (cantorTreeCode (.leaf arity)) = true := by
    rw [cantorLeafShape_correct]
  have secondValid : cantorTermArgsValid
      (cantorTreeCode arguments.toTree) = true := by
    simp [cantorTermArgsValid_correct, cantorTreeOf_code,
      TermArgs.ofTree_toTree]
  change lobBinaryBodyConclusion 12 cantorLeafShape cantorTermArgsValid
    lobPrimitiveZeroFormula
      (Tree.node (.leaf 12) (.node (.leaf arity) arguments.toTree)).code = _
  rw [lobBinaryBodyConclusion_complete 12 _ _ lobPrimitiveZeroFormula
    (.leaf arity) arguments.toTree firstValid secondValid]
  have treeEq : Kafes.Sayi.Coded.toTree arguments = arguments.toTree := rfl
  have encoded : cantorTreeCode arguments.toTree = cantorEncode arguments := by
    simp [cantorEncode, treeEq]
  rw [encoded]
  simpa [lobPrimitiveZeroFormula, cantorTreeCode,
    cantorConclusionCode, Proof.conclusion] using
    (cantorPrimitiveZeroCode_correct arity arguments)

theorem lobPrimitiveZeroLeaf_sound (input : Nat)
    (accepted : lobBinaryBodyConclusion 12 cantorLeafShape
      cantorTermArgsValid lobPrimitiveZeroFormula input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobBinaryBodyConclusion 12 cantorLeafShape
        cantorTermArgsValid lobPrimitiveZeroFormula input =
          axiomCode.formula.cantorCode + 1 := by
  obtain ⟨arityTree, argumentsTree, inputEq, firstValid, secondValid⟩ :=
    lobBinaryBodyConclusion_certificate 12 cantorLeafShape
      cantorTermArgsValid lobPrimitiveZeroFormula input accepted
  cases arityTree with
  | node _ _ => simp [cantorLeafShape_correct] at firstValid
  | leaf arity =>
      have decodedValid : (TermArgs.ofTree argumentsTree).isSome = true := by
        simpa only [cantorTermArgsValid_correct, cantorTreeOf_code] using
          secondValid
      cases decoded : TermArgs.ofTree argumentsTree with
      | none => simp [decoded] at decodedValid
      | some arguments =>
          have canonical : arguments.toTree = argumentsTree :=
            TermArgs.toTree_of_ofTree arguments argumentsTree decoded
          have codeEq : input =
              (AxiomCode.primitiveZero arity arguments).code := by
            calc
              input = (Tree.node (.leaf 12)
                (.node (.leaf arity) argumentsTree)).code := inputEq
              _ = (Tree.node (.leaf 12)
                (.node (.leaf arity) arguments.toTree)).code := by rw [canonical]
              _ = (AxiomCode.primitiveZero arity arguments).code := rfl
          exact ⟨_, codeEq,
            by rw [codeEq]; exact lobPrimitiveZeroLeaf_complete arity arguments⟩

def lobTripleBodyConclusion (tag : Nat)
    (firstValid secondValid thirdValid : Nat → Bool)
    (formulaCode : Nat → Nat → Nat → Nat) (input : Nat) : Nat :=
  let treeCode := bitToCantorCode input
  let bodyCode := cantorRight (treeCode / 2)
  let pairCode := bodyCode / 2
  let restCode := cantorRight pairCode
  let innerCode := restCode / 2
  if cantorTaggedTripleValid tag firstValid secondValid thirdValid treeCode then
    formulaCode (cantorLeft pairCode)
      (cantorLeft innerCode) (cantorRight innerCode)
  else 0

theorem lobTripleBodyConclusion_primrec (tag : Nat)
    (firstValid secondValid thirdValid : Nat → Bool)
    (firstPrimitive : Primrec firstValid)
    (secondPrimitive : Primrec secondValid)
    (thirdPrimitive : Primrec thirdValid)
    (formulaCode : Nat → Nat → Nat → Nat)
    (formulaPrimitive : Primrec (fun input : Nat × Nat × Nat =>
      formulaCode input.1 input.2.1 input.2.2)) :
    Primrec (lobTripleBodyConclusion tag firstValid secondValid
      thirdValid formulaCode) := by
  have checked : PrimrecPred (fun input : Nat =>
      cantorTaggedTripleValid tag firstValid secondValid thirdValid
        (bitToCantorCode input) = true) :=
    Primrec.eq.comp
      ((cantorTaggedTripleValid_primrec tag firstValid secondValid
        thirdValid firstPrimitive secondPrimitive thirdPrimitive).comp
          bitToCantorCode_primrec)
      (Primrec.const true)
  have outerHalf : Primrec (fun input : Nat => bitToCantorCode input / 2) :=
    Primrec.nat_div.comp bitToCantorCode_primrec (Primrec.const 2)
  have body : Primrec (fun input : Nat =>
      cantorRight (bitToCantorCode input / 2)) :=
    cantorRight_primrec.comp outerHalf
  have bodyHalf : Primrec (fun input : Nat =>
      cantorRight (bitToCantorCode input / 2) / 2) :=
    Primrec.nat_div.comp body (Primrec.const 2)
  have first : Primrec (fun input : Nat =>
      cantorLeft (cantorRight (bitToCantorCode input / 2) / 2)) :=
    cantorLeft_primrec.comp bodyHalf
  have rest : Primrec (fun input : Nat =>
      cantorRight (cantorRight (bitToCantorCode input / 2) / 2)) :=
    cantorRight_primrec.comp bodyHalf
  have restHalf : Primrec (fun input : Nat =>
      cantorRight (cantorRight (bitToCantorCode input / 2) / 2) / 2) :=
    Primrec.nat_div.comp rest (Primrec.const 2)
  have second : Primrec (fun input : Nat =>
      cantorLeft (cantorRight
        (cantorRight (bitToCantorCode input / 2) / 2) / 2)) :=
    cantorLeft_primrec.comp restHalf
  have third : Primrec (fun input : Nat =>
      cantorRight (cantorRight
        (cantorRight (bitToCantorCode input / 2) / 2) / 2)) :=
    cantorRight_primrec.comp restHalf
  exact (Primrec.ite checked
    (formulaPrimitive.comp (Primrec.pair first (Primrec.pair second third)))
    (Primrec.const 0)).of_eq (fun _ => rfl)

theorem lobTripleBodyConclusion_complete (tag : Nat)
    (firstValid secondValid thirdValid : Nat → Bool)
    (formulaCode : Nat → Nat → Nat → Nat)
    (first second third : Tree)
    (validFirst : firstValid (cantorTreeCode first) = true)
    (validSecond : secondValid (cantorTreeCode second) = true)
    (validThird : thirdValid (cantorTreeCode third) = true) :
    lobTripleBodyConclusion tag firstValid secondValid thirdValid formulaCode
        (Tree.node (.leaf tag)
          (.node first (.node second third))).code =
      formulaCode (cantorTreeCode first)
        (cantorTreeCode second) (cantorTreeCode third) := by
  let rest := Tree.node second third
  let body := Tree.node first rest
  have converted : bitToCantorCode (Tree.node (.leaf tag) body).code =
      cantorTreeCode (.node (.leaf tag) body) := bitToCantorCode_of_tree _
  have valid : cantorTaggedTripleValid tag firstValid secondValid thirdValid
      (cantorTreeCode (.node (.leaf tag) body)) = true := by
    change cantorTaggedValid
      (cantorNodeShape firstValid (cantorNodeShape secondValid thirdValid))
        tag (cantorTreeCode (.node (.leaf tag) body)) = true
    rw [cantorTaggedValid_correct _
      (fun tree => cantorNodeShape firstValid
        (cantorNodeShape secondValid thirdValid) (cantorTreeCode tree))
      (fun _ => rfl) tag _]
    simp [body, rest, cantorNodeShape_correct,
      validFirst, validSecond, validThird]
  have outerHalf : cantorTreeCode (.node (.leaf tag) body) / 2 =
      cantorPair (cantorTreeCode (.leaf tag)) (cantorTreeCode body) := by
    simp only [cantorTreeCode]
    omega
  have bodyHalf : cantorTreeCode body / 2 =
      cantorPair (cantorTreeCode first) (cantorTreeCode rest) := by
    simp only [body, cantorTreeCode]
    omega
  have restHalf : cantorTreeCode rest / 2 =
      cantorPair (cantorTreeCode second) (cantorTreeCode third) := by
    simp only [rest, cantorTreeCode]
    omega
  change lobTripleBodyConclusion tag firstValid secondValid thirdValid
    formulaCode (Tree.node (.leaf tag) body).code = _
  simp only [lobTripleBodyConclusion, converted, valid, ite_true,
    outerHalf, cantorRight_pair, bodyHalf, cantorLeft_pair,
    restHalf]

theorem lobTripleBodyConclusion_certificate (tag : Nat)
    (firstValid secondValid thirdValid : Nat → Bool)
    (formulaCode : Nat → Nat → Nat → Nat) (input : Nat)
    (accepted : lobTripleBodyConclusion tag firstValid secondValid
      thirdValid formulaCode input ≠ 0) :
    ∃ first second third : Tree,
      input = (Tree.node (.leaf tag)
        (.node first (.node second third))).code ∧
      firstValid (cantorTreeCode first) = true ∧
      secondValid (cantorTreeCode second) = true ∧
      thirdValid (cantorTreeCode third) = true := by
  have checked : cantorTaggedTripleValid tag firstValid secondValid thirdValid
      (bitToCantorCode input) = true := by
    by_contra rejected
    have falseCheck : cantorTaggedTripleValid tag firstValid secondValid thirdValid
        (bitToCantorCode input) = false := by
      cases check : cantorTaggedTripleValid tag firstValid secondValid thirdValid
          (bitToCantorCode input) <;> simp_all
    exact accepted (by simp [lobTripleBodyConclusion, falseCheck])
  obtain ⟨body, inputEq, valid⟩ := lobTaggedBody_certificate tag
    (cantorNodeShape firstValid
      (cantorNodeShape secondValid thirdValid)) input checked
  cases body with
  | leaf _ => simp [cantorNodeShape_correct] at valid
  | node first rest =>
      rw [cantorNodeShape_correct] at valid
      obtain ⟨validFirst, validRest⟩ := Bool.and_eq_true_iff.mp valid
      cases rest with
      | leaf _ => simp [cantorNodeShape_correct] at validRest
      | node second third =>
          rw [cantorNodeShape_correct] at validRest
          obtain ⟨validSecond, validThird⟩ :=
            Bool.and_eq_true_iff.mp validRest
          exact ⟨first, second, third, inputEq, validFirst,
            validSecond, validThird⟩

theorem lobDistributeLeaf_primrec :
    Primrec (lobTripleBodyConclusion 1 cantorFormulaValid
      cantorFormulaValid cantorFormulaValid cantorDistributeCode) :=
  lobTripleBodyConclusion_primrec 1 _ _ _
    cantorFormulaValid_primrec cantorFormulaValid_primrec
    cantorFormulaValid_primrec _ cantorDistributeCode_primrec

theorem lobDistributeLeaf_complete (first middle last : Formula) :
    lobTripleBodyConclusion 1 cantorFormulaValid cantorFormulaValid
        cantorFormulaValid cantorDistributeCode
        (AxiomCode.distribute first middle last).code =
      (AxiomCode.distribute first middle last).formula.cantorCode + 1 := by
  have valid (formula : Formula) :
      cantorFormulaValid (cantorTreeCode formula.toTree) = true := by
    simp [cantorFormulaValid_correct, cantorTreeOf_code,
      Formula.ofTree_toTree]
  change lobTripleBodyConclusion 1 cantorFormulaValid cantorFormulaValid
    cantorFormulaValid cantorDistributeCode
      (Tree.node (.leaf 1)
        (.node first.toTree (.node middle.toTree last.toTree))).code = _
  rw [lobTripleBodyConclusion_complete 1 _ _ _ cantorDistributeCode
    first.toTree middle.toTree last.toTree (valid first)
    (valid middle) (valid last), lobFormulaTreeCode first,
    lobFormulaTreeCode middle, lobFormulaTreeCode last]
  simpa [cantorConclusionCode, Proof.conclusion] using
    (cantorDistributeCode_correct first middle last)

theorem lobDistributeLeaf_sound (input : Nat)
    (accepted : lobTripleBodyConclusion 1 cantorFormulaValid
      cantorFormulaValid cantorFormulaValid cantorDistributeCode input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobTripleBodyConclusion 1 cantorFormulaValid
        cantorFormulaValid cantorFormulaValid cantorDistributeCode input =
          axiomCode.formula.cantorCode + 1 := by
  obtain ⟨firstTree, middleTree, lastTree, inputEq,
      firstValid, middleValid, lastValid⟩ :=
    lobTripleBodyConclusion_certificate 1 cantorFormulaValid
      cantorFormulaValid cantorFormulaValid cantorDistributeCode input accepted
  have decodedFirst : (Formula.ofTree firstTree).isSome = true := by
    simpa only [cantorFormulaValid_correct, cantorTreeOf_code] using firstValid
  have decodedMiddle : (Formula.ofTree middleTree).isSome = true := by
    simpa only [cantorFormulaValid_correct, cantorTreeOf_code] using middleValid
  have decodedLast : (Formula.ofTree lastTree).isSome = true := by
    simpa only [cantorFormulaValid_correct, cantorTreeOf_code] using lastValid
  cases firstDecode : Formula.ofTree firstTree with
  | none => simp [firstDecode] at decodedFirst
  | some first =>
      cases middleDecode : Formula.ofTree middleTree with
      | none => simp [middleDecode] at decodedMiddle
      | some middle =>
          cases lastDecode : Formula.ofTree lastTree with
          | none => simp [lastDecode] at decodedLast
          | some last =>
              have firstTreeEq : first.toTree = firstTree :=
                Formula.toTree_of_ofTree first firstTree firstDecode
              have middleTreeEq : middle.toTree = middleTree :=
                Formula.toTree_of_ofTree middle middleTree middleDecode
              have lastTreeEq : last.toTree = lastTree :=
                Formula.toTree_of_ofTree last lastTree lastDecode
              have axiomCode : input =
                  (AxiomCode.distribute first middle last).code := by
                calc
                  input = (Tree.node (.leaf 1)
                    (.node firstTree (.node middleTree lastTree))).code :=
                      inputEq
                  _ = (Tree.node (.leaf 1)
                    (.node first.toTree
                      (.node middle.toTree last.toTree))).code := by
                        rw [firstTreeEq, middleTreeEq, lastTreeEq]
                  _ = (AxiomCode.distribute first middle last).code := rfl
              refine ⟨_, axiomCode, ?_⟩
              rw [axiomCode]
              exact lobDistributeLeaf_complete first middle last

def lobProjectionFormula (arityCode indexCode argumentsCode : Nat) : Nat :=
  cantorPrimitiveProjectionCode (arityCode / 2) (indexCode / 2)
    argumentsCode

theorem lobProjectionFormula_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobProjectionFormula input.1 input.2.1 input.2.2) := by
  have arity : Primrec (fun input : Nat × Nat × Nat => input.1 / 2) :=
    Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
  have index : Primrec (fun input : Nat × Nat × Nat => input.2.1 / 2) :=
    Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)
  have arguments : Primrec (fun input : Nat × Nat × Nat => input.2.2) :=
    Primrec.snd.comp Primrec.snd
  exact (cantorPrimitiveProjectionCode_primrec.comp
    (Primrec.pair arity (Primrec.pair index arguments))).of_eq
      (fun _ => rfl)

theorem lobProjectionLeaf_primrec :
    Primrec (lobTripleBodyConclusion 14 cantorLeafShape
      cantorLeafShape cantorTermArgsValid lobProjectionFormula) :=
  lobTripleBodyConclusion_primrec 14 _ _ _
    cantorLeafShape_primrec cantorLeafShape_primrec
    cantorTermArgsValid_primrec _ lobProjectionFormula_primrec

theorem lobProjectionLeaf_complete (arity index : Nat)
    (arguments : TermArgs) :
    lobTripleBodyConclusion 14 cantorLeafShape cantorLeafShape
        cantorTermArgsValid lobProjectionFormula
        (AxiomCode.primitiveProjection arity index arguments).code =
      (AxiomCode.primitiveProjection arity index arguments).formula.cantorCode + 1 := by
  have leafValid (value : Nat) :
      cantorLeafShape (cantorTreeCode (.leaf value)) = true := by
    rw [cantorLeafShape_correct]
  have argumentsValid : cantorTermArgsValid
      (cantorTreeCode arguments.toTree) = true := by
    simp [cantorTermArgsValid_correct, cantorTreeOf_code,
      TermArgs.ofTree_toTree]
  change lobTripleBodyConclusion 14 cantorLeafShape cantorLeafShape
    cantorTermArgsValid lobProjectionFormula
      (Tree.node (.leaf 14) (.node (.leaf arity)
        (.node (.leaf index) arguments.toTree))).code = _
  rw [lobTripleBodyConclusion_complete 14 _ _ _ lobProjectionFormula
    (.leaf arity) (.leaf index) arguments.toTree
    (leafValid arity) (leafValid index) argumentsValid]
  have treeEq : Kafes.Sayi.Coded.toTree arguments = arguments.toTree := rfl
  have encoded : cantorTreeCode arguments.toTree = cantorEncode arguments := by
    simp [cantorEncode, treeEq]
  rw [encoded]
  simpa [lobProjectionFormula, cantorTreeCode,
    cantorConclusionCode, Proof.conclusion] using
    (cantorPrimitiveProjectionCode_correct arity index arguments)

theorem lobProjectionLeaf_sound (input : Nat)
    (accepted : lobTripleBodyConclusion 14 cantorLeafShape cantorLeafShape
      cantorTermArgsValid lobProjectionFormula input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobTripleBodyConclusion 14 cantorLeafShape cantorLeafShape
        cantorTermArgsValid lobProjectionFormula input =
          axiomCode.formula.cantorCode + 1 := by
  obtain ⟨arityTree, indexTree, argumentsTree, inputEq,
      arityValid, indexValid, argumentsValid⟩ :=
    lobTripleBodyConclusion_certificate 14 cantorLeafShape
      cantorLeafShape cantorTermArgsValid lobProjectionFormula input accepted
  cases arityTree with
  | node _ _ => simp [cantorLeafShape_correct] at arityValid
  | leaf arity =>
      cases indexTree with
      | node _ _ => simp [cantorLeafShape_correct] at indexValid
      | leaf index =>
          have decodedValid : (TermArgs.ofTree argumentsTree).isSome = true := by
            simpa only [cantorTermArgsValid_correct, cantorTreeOf_code] using
              argumentsValid
          cases decoded : TermArgs.ofTree argumentsTree with
          | none => simp [decoded] at decodedValid
          | some arguments =>
              have canonical : arguments.toTree = argumentsTree :=
                TermArgs.toTree_of_ofTree arguments argumentsTree decoded
              have codeEq : input =
                  (AxiomCode.primitiveProjection arity index arguments).code := by
                calc
                  input = (Tree.node (.leaf 14) (.node (.leaf arity)
                    (.node (.leaf index) argumentsTree))).code := inputEq
                  _ = (Tree.node (.leaf 14) (.node (.leaf arity)
                    (.node (.leaf index) arguments.toTree))).code := by
                      rw [canonical]
                  _ = (AxiomCode.primitiveProjection arity index arguments).code :=
                    rfl
              refine ⟨_, codeEq, ?_⟩
              rw [codeEq]
              exact lobProjectionLeaf_complete arity index arguments

def lobRecursionZeroFormula (base step arityArguments : Nat) : Nat :=
  let pairCode := arityArguments / 2
  cantorPrimitiveRecursionZeroCode base step
    (cantorLeft pairCode / 2) (cantorRight pairCode)

private def lobRecZeroFunction (packed : Nat) : Nat :=
  cantorRecursionFunctionCode (cantorLeft packed)
    (cantorLeft (cantorRight packed))
    (cantorLeft (cantorRight (cantorRight packed) / 2) / 2)

private theorem lobRecZeroFunction_primrec : Primrec lobRecZeroFunction := by
  have rest : Primrec (fun packed : Nat =>
      cantorRight (cantorRight packed)) :=
    cantorRight_primrec.comp cantorRight_primrec
  have half : Primrec (fun packed : Nat =>
      cantorRight (cantorRight packed) / 2) :=
    Primrec.nat_div.comp rest (Primrec.const 2)
  have arityCode : Primrec (fun packed : Nat =>
      cantorLeft (cantorRight (cantorRight packed) / 2)) :=
    cantorLeft_primrec.comp half
  have arity : Primrec (fun packed : Nat =>
      cantorLeft (cantorRight (cantorRight packed) / 2) / 2) :=
    Primrec.nat_div.comp arityCode (Primrec.const 2)
  have step : Primrec (fun packed : Nat =>
      cantorLeft (cantorRight packed)) :=
    cantorLeft_primrec.comp cantorRight_primrec
  exact (cantorRecursionFunctionCode_primrec.comp
    (Primrec.pair cantorLeft_primrec (Primrec.pair step arity))).of_eq
      (fun _ => rfl)

private def lobRecZeroArguments (packed : Nat) : Nat :=
  cantorRight (cantorRight (cantorRight packed) / 2)

private theorem lobRecZeroArguments_primrec :
    Primrec lobRecZeroArguments := by
  have rest : Primrec (fun packed : Nat =>
      cantorRight (cantorRight packed)) :=
    cantorRight_primrec.comp cantorRight_primrec
  have half : Primrec (fun packed : Nat =>
      cantorRight (cantorRight packed) / 2) :=
    Primrec.nat_div.comp rest (Primrec.const 2)
  exact (cantorRight_primrec.comp half).of_eq (fun _ => rfl)

private def lobRecZeroLeft (packed : Nat) : Nat :=
  cantorTermCallCode (lobRecZeroFunction packed)
    (cantorTermNodeCode 0 (lobRecZeroArguments packed))

private theorem lobRecZeroLeft_primrec : Primrec lobRecZeroLeft := by
  have zeroArguments : Primrec (fun packed : Nat =>
      cantorTermNodeCode 0 (lobRecZeroArguments packed)) :=
    cantorTermNodeCode_primrec.comp (Primrec.const 0)
      lobRecZeroArguments_primrec
  exact (cantorTermCallCode_primrec.comp
    lobRecZeroFunction_primrec zeroArguments).of_eq (fun _ => rfl)

private def lobRecZeroRight (packed : Nat) : Nat :=
  cantorTermCallCode (cantorLeft packed) (lobRecZeroArguments packed)

private theorem lobRecZeroRight_primrec : Primrec lobRecZeroRight :=
  (cantorTermCallCode_primrec.comp
    cantorLeft_primrec lobRecZeroArguments_primrec).of_eq (fun _ => rfl)

private def lobRecZeroPacked (packed : Nat) : Nat :=
  cantorEqualCode (lobRecZeroLeft packed) (lobRecZeroRight packed) + 1

private theorem lobRecZeroPacked_primrec : Primrec lobRecZeroPacked :=
  (Primrec.succ.comp (cantorEqualCode_primrec.comp
    lobRecZeroLeft_primrec lobRecZeroRight_primrec)).of_eq (fun _ => rfl)

private theorem lobRecZeroPacked_eq (base step arityArguments : Nat) :
    lobRecZeroPacked (cantorPair base (cantorPair step arityArguments)) =
      lobRecursionZeroFormula base step arityArguments := by
  simp only [lobRecZeroPacked, lobRecZeroLeft, lobRecZeroRight,
    lobRecZeroFunction, lobRecZeroArguments, cantorLeft_pair,
    cantorRight_pair, lobRecursionZeroFormula,
    cantorPrimitiveRecursionZeroCode]

theorem lobRecursionZeroFormula_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobRecursionZeroFormula input.1 input.2.1 input.2.2) := by
  have packed : Primrec (fun input : Nat × Nat × Nat =>
      cantorPair input.1 (cantorPair input.2.1 input.2.2)) :=
    cantorPair_primrec.comp Primrec.fst
      (cantorPair_primrec.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))
  simpa only [lobRecZeroPacked_eq] using
    (lobRecZeroPacked_primrec.comp packed)

theorem lobRecursionZeroLeaf_primrec :
    Primrec (lobTripleBodyConclusion 16 cantorPRCodeValid
      cantorPRCodeValid cantorArityArgumentsValid
      lobRecursionZeroFormula) :=
  lobTripleBodyConclusion_primrec 16 _ _ _
    cantorPRCodeValid_primrec cantorPRCodeValid_primrec
    cantorArityArgumentsValid_primrec _ lobRecursionZeroFormula_primrec

theorem lobRecursionZeroLeaf_complete (base step : PRCode) (arity : Nat)
    (arguments : TermArgs) :
    lobTripleBodyConclusion 16 cantorPRCodeValid cantorPRCodeValid
        cantorArityArgumentsValid lobRecursionZeroFormula
        (AxiomCode.primitiveRecursionZero base step arity arguments).code =
      (AxiomCode.primitiveRecursionZero base step arity arguments).formula.cantorCode + 1 := by
  have baseValid : cantorPRCodeValid (cantorTreeCode base.toTree) = true := by
    simp [cantorPRCodeValid_correct, cantorTreeOf_code, PRCode.ofTree_toTree]
  have stepValid : cantorPRCodeValid (cantorTreeCode step.toTree) = true := by
    simp [cantorPRCodeValid_correct, cantorTreeOf_code, PRCode.ofTree_toTree]
  have restValid : cantorArityArgumentsValid
      (cantorTreeCode (.node (.leaf arity) arguments.toTree)) = true := by
    simp [cantorArityArgumentsValid_correct, TermArgs.ofTree_toTree]
  change lobTripleBodyConclusion 16 cantorPRCodeValid cantorPRCodeValid
    cantorArityArgumentsValid lobRecursionZeroFormula
    (Tree.node (.leaf 16) (.node base.toTree
      (.node step.toTree (.node (.leaf arity) arguments.toTree)))).code = _
  rw [lobTripleBodyConclusion_complete 16 _ _ _ lobRecursionZeroFormula
    base.toTree step.toTree (.node (.leaf arity) arguments.toTree)
    baseValid stepValid restValid]
  have encodedBase : cantorTreeCode base.toTree = cantorEncode base := rfl
  have encodedStep : cantorTreeCode step.toTree = cantorEncode step := rfl
  have encodedArguments : cantorTreeCode arguments.toTree =
      cantorEncode arguments := rfl
  rw [encodedBase, encodedStep]
  have thirdHalf :
      cantorTreeCode (.node (.leaf arity) arguments.toTree) / 2 =
        cantorPair (2 * arity) (cantorEncode arguments) := by
    simp only [cantorTreeCode, encodedArguments]
    omega
  have extracted : lobRecursionZeroFormula (cantorEncode base)
      (cantorEncode step)
      (cantorTreeCode (.node (.leaf arity) arguments.toTree)) =
      cantorPrimitiveRecursionZeroCode (cantorEncode base)
        (cantorEncode step) arity (cantorEncode arguments) := by
    simp only [lobRecursionZeroFormula, thirdHalf,
      cantorLeft_pair, cantorRight_pair]
    congr 1
    omega
  rw [extracted, cantorPrimitiveRecursionZeroCode_correct]
  rfl

theorem lobRecursionZeroLeaf_sound (input : Nat)
    (accepted : lobTripleBodyConclusion 16 cantorPRCodeValid
      cantorPRCodeValid cantorArityArgumentsValid
      lobRecursionZeroFormula input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobTripleBodyConclusion 16 cantorPRCodeValid cantorPRCodeValid
        cantorArityArgumentsValid lobRecursionZeroFormula input =
          axiomCode.formula.cantorCode + 1 := by
  obtain ⟨baseTree, stepTree, restTree, inputEq,
      baseValid, stepValid, restValid⟩ :=
    lobTripleBodyConclusion_certificate 16 cantorPRCodeValid
      cantorPRCodeValid cantorArityArgumentsValid
      lobRecursionZeroFormula input accepted
  have baseDecoded : (PRCode.ofTree baseTree).isSome = true := by
    simpa only [cantorPRCodeValid_correct, cantorTreeOf_code] using baseValid
  have stepDecoded : (PRCode.ofTree stepTree).isSome = true := by
    simpa only [cantorPRCodeValid_correct, cantorTreeOf_code] using stepValid
  cases baseCase : PRCode.ofTree baseTree with
  | none => simp [baseCase] at baseDecoded
  | some base =>
    cases stepCase : PRCode.ofTree stepTree with
    | none => simp [stepCase] at stepDecoded
    | some step =>
      cases restTree with
      | leaf _ => simp [cantorArityArgumentsValid_correct] at restValid
      | node arityTree argumentsTree =>
        cases arityTree with
        | node _ _ => simp [cantorArityArgumentsValid_correct] at restValid
        | leaf arity =>
          have argumentsDecoded :
              (TermArgs.ofTree argumentsTree).isSome = true := by
            simpa only [cantorArityArgumentsValid_correct] using restValid
          cases argumentsCase : TermArgs.ofTree argumentsTree with
          | none => simp [argumentsCase] at argumentsDecoded
          | some arguments =>
            have canonicalBase : base.toTree = baseTree :=
              PRCode.toTree_of_ofTree base baseTree baseCase
            have canonicalStep : step.toTree = stepTree :=
              PRCode.toTree_of_ofTree step stepTree stepCase
            have canonicalArguments : arguments.toTree = argumentsTree :=
              TermArgs.toTree_of_ofTree arguments argumentsTree argumentsCase
            have codeEq : input =
                (AxiomCode.primitiveRecursionZero base step arity arguments).code := by
              calc
                input = (Tree.node (.leaf 16) (.node baseTree
                  (.node stepTree (.node (.leaf arity) argumentsTree)))).code :=
                    inputEq
                _ = (Tree.node (.leaf 16) (.node base.toTree
                  (.node step.toTree (.node (.leaf arity)
                    arguments.toTree)))).code := by
                      rw [canonicalBase, canonicalStep, canonicalArguments]
                _ = (AxiomCode.primitiveRecursionZero base step arity
                  arguments).code := rfl
            exact ⟨_, codeEq, by
              rw [codeEq]
              exact lobRecursionZeroLeaf_complete base step arity arguments⟩

def lobRecursionSuccessorCode (base step arity counter arguments : Nat) : Nat :=
  let recursive := cantorRecursionFunctionCode base step arity
  let previous := cantorTermCallCode recursive
    (cantorTermNodeCode counter arguments)
  cantorEqualCode
    (cantorTermCallCode recursive
      (cantorTermNodeCode (cantorTermSuccessorCode counter) arguments))
    (cantorTermCallCode step
      (cantorTermNodeCode counter
        (cantorTermNodeCode previous arguments))) + 1

theorem lobRecursionSuccessorCode_correct (base step : PRCode)
    (arity : Nat) (counter : Term) (arguments : TermArgs) :
    lobRecursionSuccessorCode (cantorEncode base) (cantorEncode step)
        arity counter.cantorCode (cantorEncode arguments) =
      cantorConclusionCode (Proof.fromAxiom
        (.primitiveRecursionSuccessor base step arity counter
          arguments)).conclusion := rfl

def lobRecursionSuccessorFormula (base step counterArguments : Nat) : Nat :=
  let outer := counterArguments / 2
  let inner := cantorRight outer / 2
  lobRecursionSuccessorCode base step (cantorLeft outer / 2)
    (cantorLeft inner) (cantorRight inner)

private def lobRecSuccCounter (packed : Nat) : Nat :=
  cantorLeft (lobRecZeroArguments packed / 2)

private theorem lobRecSuccCounter_primrec : Primrec lobRecSuccCounter :=
  (cantorLeft_primrec.comp
    (Primrec.nat_div.comp lobRecZeroArguments_primrec
      (Primrec.const 2))).of_eq (fun _ => rfl)

private def lobRecSuccArguments (packed : Nat) : Nat :=
  cantorRight (lobRecZeroArguments packed / 2)

private theorem lobRecSuccArguments_primrec :
    Primrec lobRecSuccArguments :=
  (cantorRight_primrec.comp
    (Primrec.nat_div.comp lobRecZeroArguments_primrec
      (Primrec.const 2))).of_eq (fun _ => rfl)

private def lobRecSuccPrevious (packed : Nat) : Nat :=
  cantorTermCallCode (lobRecZeroFunction packed)
    (cantorTermNodeCode (lobRecSuccCounter packed)
      (lobRecSuccArguments packed))

private theorem lobRecSuccPrevious_primrec :
    Primrec lobRecSuccPrevious := by
  have selected : Primrec (fun packed : Nat =>
      cantorTermNodeCode (lobRecSuccCounter packed)
        (lobRecSuccArguments packed)) :=
    cantorTermNodeCode_primrec.comp lobRecSuccCounter_primrec
      lobRecSuccArguments_primrec
  exact (cantorTermCallCode_primrec.comp
    lobRecZeroFunction_primrec selected).of_eq (fun _ => rfl)

private def lobRecSuccLeft (packed : Nat) : Nat :=
  cantorTermCallCode (lobRecZeroFunction packed)
    (cantorTermNodeCode (cantorTermSuccessorCode (lobRecSuccCounter packed))
      (lobRecSuccArguments packed))

private theorem lobRecSuccLeft_primrec : Primrec lobRecSuccLeft := by
  have successor : Primrec (fun packed : Nat =>
      cantorTermSuccessorCode (lobRecSuccCounter packed)) :=
    cantorTermSuccessorCode_primrec.comp lobRecSuccCounter_primrec
  have arguments : Primrec (fun packed : Nat =>
      cantorTermNodeCode
        (cantorTermSuccessorCode (lobRecSuccCounter packed))
        (lobRecSuccArguments packed)) :=
    cantorTermNodeCode_primrec.comp successor
      lobRecSuccArguments_primrec
  exact (cantorTermCallCode_primrec.comp
    lobRecZeroFunction_primrec arguments).of_eq (fun _ => rfl)

private def lobRecSuccRight (packed : Nat) : Nat :=
  cantorTermCallCode (cantorLeft (cantorRight packed))
    (cantorTermNodeCode (lobRecSuccCounter packed)
      (cantorTermNodeCode (lobRecSuccPrevious packed)
        (lobRecSuccArguments packed)))

private theorem lobRecSuccRight_primrec : Primrec lobRecSuccRight := by
  have step : Primrec (fun packed : Nat =>
      cantorLeft (cantorRight packed)) :=
    cantorLeft_primrec.comp cantorRight_primrec
  have nested : Primrec (fun packed : Nat =>
      cantorTermNodeCode (lobRecSuccPrevious packed)
        (lobRecSuccArguments packed)) :=
    cantorTermNodeCode_primrec.comp lobRecSuccPrevious_primrec
      lobRecSuccArguments_primrec
  have arguments : Primrec (fun packed : Nat =>
      cantorTermNodeCode (lobRecSuccCounter packed)
        (cantorTermNodeCode (lobRecSuccPrevious packed)
          (lobRecSuccArguments packed))) :=
    cantorTermNodeCode_primrec.comp lobRecSuccCounter_primrec nested
  exact (cantorTermCallCode_primrec.comp step arguments).of_eq (fun _ => rfl)

private def lobRecSuccPacked (packed : Nat) : Nat :=
  cantorEqualCode (lobRecSuccLeft packed) (lobRecSuccRight packed) + 1

private theorem lobRecSuccPacked_primrec : Primrec lobRecSuccPacked :=
  (Primrec.succ.comp (cantorEqualCode_primrec.comp
    lobRecSuccLeft_primrec lobRecSuccRight_primrec)).of_eq (fun _ => rfl)

private theorem lobRecSuccPacked_eq (base step counterArguments : Nat) :
    lobRecSuccPacked (cantorPair base (cantorPair step counterArguments)) =
      lobRecursionSuccessorFormula base step counterArguments := by
  simp only [lobRecSuccPacked, lobRecSuccLeft, lobRecSuccRight,
    lobRecSuccPrevious, lobRecSuccCounter, lobRecSuccArguments,
    lobRecZeroFunction, lobRecZeroArguments, cantorLeft_pair,
    cantorRight_pair, lobRecursionSuccessorFormula,
    lobRecursionSuccessorCode]

theorem lobRecursionSuccessorFormula_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      lobRecursionSuccessorFormula input.1 input.2.1 input.2.2) := by
  have packed : Primrec (fun input : Nat × Nat × Nat =>
      cantorPair input.1 (cantorPair input.2.1 input.2.2)) :=
    cantorPair_primrec.comp Primrec.fst
      (cantorPair_primrec.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))
  simpa only [lobRecSuccPacked_eq] using
    (lobRecSuccPacked_primrec.comp packed)

theorem lobRecursionSuccessorLeaf_primrec :
    Primrec (lobTripleBodyConclusion 17 cantorPRCodeValid
      cantorPRCodeValid cantorCounterArgumentsValid
      lobRecursionSuccessorFormula) :=
  lobTripleBodyConclusion_primrec 17 _ _ _
    cantorPRCodeValid_primrec cantorPRCodeValid_primrec
    cantorCounterArgumentsValid_primrec _
    lobRecursionSuccessorFormula_primrec

theorem lobRecursionSuccessorLeaf_complete (base step : PRCode)
    (arity : Nat) (counter : Term) (arguments : TermArgs) :
    lobTripleBodyConclusion 17 cantorPRCodeValid cantorPRCodeValid
        cantorCounterArgumentsValid lobRecursionSuccessorFormula
        (AxiomCode.primitiveRecursionSuccessor base step arity counter
          arguments).code =
      (AxiomCode.primitiveRecursionSuccessor base step arity counter
        arguments).formula.cantorCode + 1 := by
  have baseValid : cantorPRCodeValid (cantorTreeCode base.toTree) = true := by
    simp [cantorPRCodeValid_correct, cantorTreeOf_code, PRCode.ofTree_toTree]
  have stepValid : cantorPRCodeValid (cantorTreeCode step.toTree) = true := by
    simp [cantorPRCodeValid_correct, cantorTreeOf_code, PRCode.ofTree_toTree]
  have restValid : cantorCounterArgumentsValid
      (cantorTreeCode (.node (.leaf arity)
        (.node counter.toTree arguments.toTree))) = true := by
    simp [cantorCounterArgumentsValid_correct, Term.ofTree_toTree,
      TermArgs.ofTree_toTree]
  change lobTripleBodyConclusion 17 cantorPRCodeValid cantorPRCodeValid
    cantorCounterArgumentsValid lobRecursionSuccessorFormula
    (Tree.node (.leaf 17) (.node base.toTree
      (.node step.toTree (.node (.leaf arity)
        (.node counter.toTree arguments.toTree))))).code = _
  rw [lobTripleBodyConclusion_complete 17 _ _ _
    lobRecursionSuccessorFormula base.toTree step.toTree
    (.node (.leaf arity) (.node counter.toTree arguments.toTree))
    baseValid stepValid restValid]
  have encodedBase : cantorTreeCode base.toTree = cantorEncode base := rfl
  have encodedStep : cantorTreeCode step.toTree = cantorEncode step := rfl
  have encodedCounter : cantorTreeCode counter.toTree =
      counter.cantorCode := rfl
  have encodedArguments : cantorTreeCode arguments.toTree =
      cantorEncode arguments := rfl
  rw [encodedBase, encodedStep]
  have thirdHalf :
      cantorTreeCode (.node (.leaf arity)
          (.node counter.toTree arguments.toTree)) / 2 =
        cantorPair (2 * arity)
          (cantorTreeCode (.node counter.toTree arguments.toTree)) := by
    simp only [cantorTreeCode]
    omega
  have innerHalf :
      cantorTreeCode (.node counter.toTree arguments.toTree) / 2 =
        cantorPair counter.cantorCode (cantorEncode arguments) := by
    simp only [cantorTreeCode, encodedCounter, encodedArguments]
    omega
  have extracted : lobRecursionSuccessorFormula (cantorEncode base)
      (cantorEncode step)
      (cantorTreeCode (.node (.leaf arity)
        (.node counter.toTree arguments.toTree))) =
      lobRecursionSuccessorCode (cantorEncode base)
        (cantorEncode step) arity counter.cantorCode
        (cantorEncode arguments) := by
    simp only [lobRecursionSuccessorFormula, thirdHalf,
      cantorLeft_pair, cantorRight_pair, innerHalf,
      cantorLeft_pair, cantorRight_pair]
    congr 1
    omega
  rw [extracted, lobRecursionSuccessorCode_correct]
  rfl

theorem lobRecursionSuccessorLeaf_sound (input : Nat)
    (accepted : lobTripleBodyConclusion 17 cantorPRCodeValid
      cantorPRCodeValid cantorCounterArgumentsValid
      lobRecursionSuccessorFormula input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobTripleBodyConclusion 17 cantorPRCodeValid cantorPRCodeValid
        cantorCounterArgumentsValid lobRecursionSuccessorFormula input =
          axiomCode.formula.cantorCode + 1 := by
  obtain ⟨baseTree, stepTree, restTree, inputEq,
      baseValid, stepValid, restValid⟩ :=
    lobTripleBodyConclusion_certificate 17 cantorPRCodeValid
      cantorPRCodeValid cantorCounterArgumentsValid
      lobRecursionSuccessorFormula input accepted
  have baseDecoded : (PRCode.ofTree baseTree).isSome = true := by
    simpa only [cantorPRCodeValid_correct, cantorTreeOf_code] using baseValid
  have stepDecoded : (PRCode.ofTree stepTree).isSome = true := by
    simpa only [cantorPRCodeValid_correct, cantorTreeOf_code] using stepValid
  cases baseCase : PRCode.ofTree baseTree with
  | none => simp [baseCase] at baseDecoded
  | some base =>
    cases stepCase : PRCode.ofTree stepTree with
    | none => simp [stepCase] at stepDecoded
    | some step =>
      cases restTree with
      | leaf _ => simp [cantorCounterArgumentsValid_correct] at restValid
      | node arityTree payloadTree =>
        cases arityTree with
        | node _ _ => simp [cantorCounterArgumentsValid_correct] at restValid
        | leaf arity =>
          cases payloadTree with
          | leaf _ => simp [cantorCounterArgumentsValid_correct] at restValid
          | node counterTree argumentsTree =>
            have both : ((Term.ofTree counterTree).isSome &&
                (TermArgs.ofTree argumentsTree).isSome) = true := by
              simpa only [cantorCounterArgumentsValid_correct] using restValid
            obtain ⟨counterValid, argumentsValid⟩ :=
              Bool.and_eq_true_iff.mp both
            cases counterCase : Term.ofTree counterTree with
            | none => simp [counterCase] at counterValid
            | some counter =>
              cases argumentsCase : TermArgs.ofTree argumentsTree with
              | none => simp [argumentsCase] at argumentsValid
              | some arguments =>
                have canonicalBase : base.toTree = baseTree :=
                  PRCode.toTree_of_ofTree base baseTree baseCase
                have canonicalStep : step.toTree = stepTree :=
                  PRCode.toTree_of_ofTree step stepTree stepCase
                have canonicalCounter : counter.toTree = counterTree :=
                  Term.toTree_of_ofTree counter counterTree counterCase
                have canonicalArguments : arguments.toTree = argumentsTree :=
                  TermArgs.toTree_of_ofTree arguments argumentsTree
                    argumentsCase
                have codeEq : input =
                    (AxiomCode.primitiveRecursionSuccessor base step arity
                      counter arguments).code := by
                  calc
                    input = (Tree.node (.leaf 17) (.node baseTree
                      (.node stepTree (.node (.leaf arity)
                        (.node counterTree argumentsTree))))).code := inputEq
                    _ = (Tree.node (.leaf 17) (.node base.toTree
                      (.node step.toTree (.node (.leaf arity)
                        (.node counter.toTree arguments.toTree))))).code := by
                          rw [canonicalBase, canonicalStep,
                            canonicalCounter, canonicalArguments]
                    _ = (AxiomCode.primitiveRecursionSuccessor base step
                      arity counter arguments).code := rfl
                exact ⟨_, codeEq, by
                  rw [codeEq]
                  exact lobRecursionSuccessorLeaf_complete
                    base step arity counter arguments⟩

def lobDirectLeafResult (input : Nat) : Nat :=
  if lobAxiomTag input = 0 then
    lobBinaryBodyConclusion 0 cantorFormulaValid cantorFormulaValid
      cantorWeakenCode input
  else if lobAxiomTag input = 1 then
    lobTripleBodyConclusion 1 cantorFormulaValid cantorFormulaValid
      cantorFormulaValid cantorDistributeCode input
  else if lobAxiomTag input = 12 then
    lobBinaryBodyConclusion 12 cantorLeafShape cantorTermArgsValid
      lobPrimitiveZeroFormula input
  else if lobAxiomTag input = 14 then
    lobTripleBodyConclusion 14 cantorLeafShape cantorLeafShape
      cantorTermArgsValid lobProjectionFormula input
  else if lobAxiomTag input = 16 then
    lobTripleBodyConclusion 16 cantorPRCodeValid cantorPRCodeValid
      cantorArityArgumentsValid lobRecursionZeroFormula input
  else if lobAxiomTag input = 17 then
    lobTripleBodyConclusion 17 cantorPRCodeValid cantorPRCodeValid
      cantorCounterArgumentsValid lobRecursionSuccessorFormula input
  else if lobAxiomTag input = 19 then
    lobBinaryBodyConclusion 19 cantorFormulaValid cantorFormulaValid
      cantorUniversalDistributeCode input
  else lobDirectUnaryResult input

theorem lobDirectLeafResult_primrec : Primrec lobDirectLeafResult := by
  have checked (tag : Nat) : PrimrecPred
      (fun input : Nat => lobAxiomTag input = tag) :=
    Primrec.eq.comp lobAxiomTag_primrec (Primrec.const tag)
  exact (Primrec.ite (checked 0) lobWeakenLeaf_primrec
    (Primrec.ite (checked 1) lobDistributeLeaf_primrec
      (Primrec.ite (checked 12) lobPrimitiveZeroLeaf_primrec
        (Primrec.ite (checked 14) lobProjectionLeaf_primrec
          (Primrec.ite (checked 16) lobRecursionZeroLeaf_primrec
            (Primrec.ite (checked 17) lobRecursionSuccessorLeaf_primrec
              (Primrec.ite (checked 19)
                lobUniversalDistributeLeaf_primrec
                lobDirectUnaryResult_primrec))))))).of_eq (fun _ => rfl)

theorem lobDirectLeafResult_sound (input : Nat)
    (accepted : lobDirectLeafResult input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobDirectLeafResult input = axiomCode.formula.cantorCode + 1 := by
  by_cases tag0 : lobAxiomTag input = 0
  · obtain ⟨axiomCode, same, result⟩ := lobWeakenLeaf_sound input
      (by simpa [lobDirectLeafResult, tag0] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectLeafResult, tag0] using result⟩
  by_cases tag1 : lobAxiomTag input = 1
  · obtain ⟨axiomCode, same, result⟩ := lobDistributeLeaf_sound input
      (by simpa [lobDirectLeafResult, tag0, tag1,
        ite_false, ite_true] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectLeafResult, tag0, tag1,
        ite_false, ite_true] using result⟩
  by_cases tag12 : lobAxiomTag input = 12
  · obtain ⟨axiomCode, same, result⟩ := lobPrimitiveZeroLeaf_sound input
      (by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        ite_false, ite_true] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        ite_false, ite_true] using result⟩
  by_cases tag14 : lobAxiomTag input = 14
  · obtain ⟨axiomCode, same, result⟩ := lobProjectionLeaf_sound input
      (by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        tag14, ite_false, ite_true] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        tag14, ite_false, ite_true] using result⟩
  by_cases tag16 : lobAxiomTag input = 16
  · obtain ⟨axiomCode, same, result⟩ := lobRecursionZeroLeaf_sound input
      (by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        tag14, tag16, ite_false, ite_true] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        tag14, tag16, ite_false, ite_true] using result⟩
  by_cases tag17 : lobAxiomTag input = 17
  · obtain ⟨axiomCode, same, result⟩ := lobRecursionSuccessorLeaf_sound input
      (by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        tag14, tag16, tag17, ite_false, ite_true] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        tag14, tag16, tag17, ite_false, ite_true] using result⟩
  by_cases tag19 : lobAxiomTag input = 19
  · obtain ⟨axiomCode, same, result⟩ :=
      lobUniversalDistributeLeaf_sound input
        (by simpa [lobDirectLeafResult, tag0, tag1, tag12,
          tag14, tag16, tag17, tag19, ite_false, ite_true]
          using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        tag14, tag16, tag17, tag19, ite_false, ite_true] using result⟩
  · obtain ⟨axiomCode, same, result⟩ := lobDirectUnaryResult_sound input
      (by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        tag14, tag16, tag17, tag19, ite_false] using accepted)
    exact ⟨axiomCode, same,
      by simpa [lobDirectLeafResult, tag0, tag1, tag12,
        tag14, tag16, tag17, tag19, ite_false] using result⟩

theorem lobDirectLeafResult_unary (tag input result : Nat)
    (matching : lobAxiomTag input = tag)
    (not0 : tag ≠ 0) (not1 : tag ≠ 1) (not12 : tag ≠ 12)
    (not14 : tag ≠ 14) (not16 : tag ≠ 16)
    (not17 : tag ≠ 17) (not19 : tag ≠ 19)
    (complete : lobDirectUnaryResult input = result) :
    lobDirectLeafResult input = result := by
  simp [lobDirectLeafResult, matching, not0, not1, not12,
    not14, not16, not17, not19, complete]

def lobDirectAxiom : AxiomCode → Prop
  | .equalitySubstitution _ _ _ => False
  | .universalEliminate _ _ => False
  | .primitiveComposition _ _ _ _ => False
  | .induction _ => False
  | _ => True

theorem lobDirectLeafResult_complete (axiomCode : AxiomCode)
    (direct : lobDirectAxiom axiomCode) :
    lobDirectLeafResult axiomCode.code =
      axiomCode.formula.cantorCode + 1 := by
  cases axiomCode with
  | weaken first second =>
      have tag : lobAxiomTag (AxiomCode.weaken first second).code = 0 :=
        lobAxiomTag_code 0 (.node first.toTree second.toTree)
      simpa [lobDirectLeafResult, tag] using
        lobWeakenLeaf_complete first second
  | distribute first middle last =>
      have tag :
          lobAxiomTag (AxiomCode.distribute first middle last).code = 1 :=
        lobAxiomTag_code 1
          (.node first.toTree (.node middle.toTree last.toTree))
      simpa [lobDirectLeafResult, tag] using
        lobDistributeLeaf_complete first middle last
  | doubleNegation formula =>
      have tag : lobAxiomTag (AxiomCode.doubleNegation formula).code = 2 :=
        lobAxiomTag_code 2 formula.toTree
      simpa [lobDirectLeafResult, lobDirectUnaryResult, tag] using
        lobDoubleNegationLeaf_complete formula
  | equalityReflexive term =>
      have tag : lobAxiomTag (AxiomCode.equalityReflexive term).code = 3 :=
        lobAxiomTag_code 3 term.toTree
      simpa [lobDirectLeafResult, lobDirectUnaryResult,
        lobDirectTermResult, lobDirectUnaryTermResult, tag] using
        lobReflexiveLeaf_complete term
  | equalitySubstitution _ _ _ =>
      simp [lobDirectAxiom] at direct
  | universalEliminate _ _ =>
      simp [lobDirectAxiom] at direct
  | universalDistribute first second =>
      have tag :
          lobAxiomTag (AxiomCode.universalDistribute first second).code = 19 :=
        lobAxiomTag_code 19 (.node first.toTree second.toTree)
      simpa [lobDirectLeafResult, tag] using
        lobUniversalDistributeLeaf_complete first second
  | zeroNotSuccessor term =>
      have tag : lobAxiomTag (AxiomCode.zeroNotSuccessor term).code = 6 :=
        lobAxiomTag_code 6 term.toTree
      simpa [lobDirectLeafResult, lobDirectUnaryResult,
        lobDirectTermResult, lobDirectUnaryTermResult, tag] using
        lobZeroNotSuccessorLeaf_complete term
  | successorInjective first second =>
      have tag :
          lobAxiomTag (AxiomCode.successorInjective first second).code = 7 :=
        lobAxiomTag_code 7 (.node first.toTree second.toTree)
      simpa [lobDirectLeafResult, lobDirectUnaryResult,
        lobDirectTermResult, tag] using
        lobSuccessorInjectiveLeaf_complete first second
  | additionZero term =>
      have tag : lobAxiomTag (AxiomCode.additionZero term).code = 8 :=
        lobAxiomTag_code 8 term.toTree
      simpa [lobDirectLeafResult, lobDirectUnaryResult,
        lobDirectTermResult, lobDirectUnaryTermResult, tag] using
        lobAdditionZeroLeaf_complete term
  | additionSuccessor first second =>
      have tag :
          lobAxiomTag (AxiomCode.additionSuccessor first second).code = 9 :=
        lobAxiomTag_code 9 (.node first.toTree second.toTree)
      simpa [lobDirectLeafResult, lobDirectUnaryResult,
        lobDirectTermResult, tag] using
        lobAdditionSuccessorLeaf_complete first second
  | multiplicationZero term =>
      have tag : lobAxiomTag (AxiomCode.multiplicationZero term).code = 10 :=
        lobAxiomTag_code 10 term.toTree
      simpa [lobDirectLeafResult, lobDirectUnaryResult,
        lobDirectTermResult, lobDirectUnaryTermResult, tag] using
        lobMultiplicationZeroLeaf_complete term
  | multiplicationSuccessor first second =>
      have tag :
          lobAxiomTag (AxiomCode.multiplicationSuccessor first second).code = 11 :=
        lobAxiomTag_code 11 (.node first.toTree second.toTree)
      simpa [lobDirectLeafResult, lobDirectUnaryResult,
        lobDirectTermResult, tag] using
        lobMultiplicationSuccessorLeaf_complete first second
  | primitiveZero arity arguments =>
      have tag : lobAxiomTag
          (AxiomCode.primitiveZero arity arguments).code = 12 :=
        lobAxiomTag_code 12 (.node (.leaf arity) arguments.toTree)
      simpa [lobDirectLeafResult, tag] using
        lobPrimitiveZeroLeaf_complete arity arguments
  | primitiveSuccessor arguments =>
      have tag :
          lobAxiomTag (AxiomCode.primitiveSuccessor arguments).code = 13 :=
        lobAxiomTag_code 13 arguments.toTree
      simpa [lobDirectLeafResult, lobDirectUnaryResult, tag] using
        lobPrimitiveSuccessorLeaf_complete arguments
  | primitiveProjection arity index arguments =>
      have tag : lobAxiomTag
          (AxiomCode.primitiveProjection arity index arguments).code = 14 :=
        lobAxiomTag_code 14
          (.node (.leaf arity) (.node (.leaf index) arguments.toTree))
      simpa [lobDirectLeafResult, tag] using
        lobProjectionLeaf_complete arity index arguments
  | primitiveComposition _ _ _ _ =>
      simp [lobDirectAxiom] at direct
  | primitiveRecursionZero base step arity arguments =>
      have tag : lobAxiomTag
          (AxiomCode.primitiveRecursionZero base step arity arguments).code =
          16 :=
        lobAxiomTag_code 16
          (.node base.toTree (.node step.toTree
            (.node (.leaf arity) arguments.toTree)))
      simpa [lobDirectLeafResult, tag] using
        lobRecursionZeroLeaf_complete base step arity arguments
  | primitiveRecursionSuccessor base step arity counter arguments =>
      have tag : lobAxiomTag (AxiomCode.primitiveRecursionSuccessor
          base step arity counter arguments).code = 17 :=
        lobAxiomTag_code 17
          (.node base.toTree (.node step.toTree
            (.node (.leaf arity) (.node counter.toTree arguments.toTree))))
      simpa [lobDirectLeafResult, tag] using
        lobRecursionSuccessorLeaf_complete base step arity counter arguments
  | induction _ =>
      simp [lobDirectAxiom] at direct

def lobDirectLeafConclusion (input : Nat) : Nat :=
  if lobDirectLeafResult input = 0 then 0
  else cantorToBitCode (lobDirectLeafResult input - 1) + 1

theorem lobDirectLeafConclusion_primrec : Primrec lobDirectLeafConclusion := by
  have zero : PrimrecPred
      (fun input : Nat => lobDirectLeafResult input = 0) :=
    Primrec.eq.comp lobDirectLeafResult_primrec (Primrec.const 0)
  have previous : Primrec (fun input : Nat =>
      lobDirectLeafResult input - 1) :=
    Primrec.nat_sub.comp lobDirectLeafResult_primrec (Primrec.const 1)
  have result : Primrec (fun input : Nat =>
      cantorToBitCode (lobDirectLeafResult input - 1) + 1) :=
    Primrec.succ.comp (cantorToBitCode_primrec.comp previous)
  exact (Primrec.ite zero (Primrec.const 0) result).of_eq (fun _ => rfl)

theorem lobDirectLeafConclusion_sound (input : Nat)
    (accepted : lobDirectLeafConclusion input ≠ 0) :
    ∃ axiomCode : AxiomCode, input = axiomCode.code ∧
      lobDirectLeafConclusion input = axiomCode.formula.code + 1 := by
  by_cases rejected : lobDirectLeafResult input = 0
  · exact False.elim (accepted (by simp [lobDirectLeafConclusion, rejected]))
  obtain ⟨axiomCode, same, result⟩ :=
    lobDirectLeafResult_sound input rejected
  refine ⟨axiomCode, same, ?_⟩
  simp [lobDirectLeafConclusion, result, cantorToBitCode_of_formula]

theorem lobDirectLeafConclusion_complete (axiomCode : AxiomCode)
    (direct : lobDirectAxiom axiomCode) :
    lobDirectLeafConclusion axiomCode.code =
      axiomCode.formula.code + 1 := by
  simp [lobDirectLeafConclusion,
    lobDirectLeafResult_complete axiomCode direct,
    cantorToBitCode_of_formula]

end Kafes.Aritmetik
