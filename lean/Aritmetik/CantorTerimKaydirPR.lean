import Aritmetik.CantorListeKatla
import Aritmetik.CantorGecerlilik

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

def cantorShiftIndex (cutoff index : Nat) : Nat :=
  if index < cutoff then index else index + 1

theorem cantorShiftIndex_primrec : Primrec₂ cantorShiftIndex := by
  have small : PrimrecPred (fun input : Nat × Nat => input.2 < input.1) :=
    Primrec.nat_lt.comp Primrec.snd Primrec.fst
  exact (Primrec.ite small Primrec.snd
    (Primrec.succ.comp Primrec.snd)).to₂.of_eq (fun _ _ => rfl)

def cantorRawNodeCode (first second : Nat) : Nat :=
  2 * cantorPair first second + 1

theorem cantorRawNodeCode_primrec : Primrec₂ cantorRawNodeCode := by
  have doubled : Primrec₂ (fun first second : Nat =>
      2 * cantorPair first second) :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 2) cantorPair_primrec
  exact (Primrec.succ.comp₂ doubled).of_eq (fun _ _ => rfl)

theorem cantorRawNodeCode_correct (first second : Tree) :
    cantorRawNodeCode (cantorTreeCode first) (cantorTreeCode second) =
      cantorTreeCode (.node first second) := rfl

def cantorBoundShiftCode (cutoff index : Nat) : Nat :=
  cantorRawNodeCode 0 (2 * cantorShiftIndex cutoff index)

theorem cantorBoundShiftCode_primrec : Primrec₂ cantorBoundShiftCode := by
  have doubled : Primrec₂ (fun cutoff index : Nat =>
      2 * cantorShiftIndex cutoff index) :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 2) cantorShiftIndex_primrec
  exact (cantorRawNodeCode_primrec.comp₂ (Primrec₂.const 0) doubled).of_eq
    (fun _ _ => rfl)

def cantorTermShiftAt (cutoff : Nat) (term : Term) : Term :=
  term.substitute (fun index => .bound (cantorShiftIndex cutoff index))

theorem cantorTermShiftAt_zero (term : Term) :
    cantorTermShiftAt 0 term = term.shift := by
  simp [cantorTermShiftAt, Term.shift, cantorShiftIndex]

theorem cantorBoundShiftCode_correct (cutoff index : Nat) :
    cantorBoundShiftCode cutoff index =
      cantorTreeCode (cantorTermShiftAt cutoff (.bound index)).toTree := by
  change cantorRawNodeCode 0 (2 * cantorShiftIndex cutoff index) =
    cantorTreeCode (.node (.leaf 0) (.leaf (cantorShiftIndex cutoff index)))
  rfl

private def termShiftState (state : List Nat) (slot : Nat) : Nat :=
  state[slot]?.getD 0

private theorem termShiftState_primrec : Primrec₂ termShiftState := by
  exact (Primrec.option_getD_default.comp Primrec.list_getElem?).to₂.of_eq
    (fun _ _ => rfl)

private def termShiftLeaf (_cutoff value : Nat) : List Nat :=
  [2 * value, 2 * value, 2 * value, 0, 0]

private theorem termShiftLeaf_primrec : Primrec₂ termShiftLeaf := by
  have code : Primrec₂ (fun _cutoff value : Nat => 2 * value) :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.right
  exact (Primrec.list_cons.comp₂ code
    (Primrec.list_cons.comp₂ code
      (Primrec.list_cons.comp₂ code
        (Primrec.list_cons.comp₂ (Primrec₂.const 0)
          (Primrec.list_cons.comp₂ (Primrec₂.const 0)
            (Primrec₂.const [])))))).of_eq (fun _ _ => rfl)

private def termShiftNode (cutoff : Nat) (left right : List Nat) : List Nat :=
  let first := termShiftState left 0
  let second := termShiftState right 0
  let shiftedFirst := termShiftState left 1
  let shiftedSecond := termShiftState right 1
  let shiftedArgs := termShiftState right 2
  let shiftedPair := termShiftState right 3
  let shiftedCall := termShiftState right 4
  let termCode :=
    if first = 0 ∧ second % 2 = 0 then
      cantorBoundShiftCode cutoff (second / 2)
    else if first = 2 then cantorRawNodeCode first shiftedSecond
    else if first = 4 then cantorRawNodeCode first shiftedPair
    else if first = 6 then cantorRawNodeCode first shiftedPair
    else if first = 8 then cantorRawNodeCode first shiftedCall
    else cantorRawNodeCode first second
  [cantorRawNodeCode first second, termCode,
    cantorRawNodeCode shiftedFirst shiftedArgs,
    cantorRawNodeCode shiftedFirst shiftedSecond,
    cantorRawNodeCode first shiftedArgs]

private theorem termShiftNode_primrec :
    Primrec (fun input : Nat × List Nat × List Nat =>
      termShiftNode input.1 input.2.1 input.2.2) := by
  let Input := Nat × List Nat × List Nat
  let first : Input → Nat := fun input => termShiftState input.2.1 0
  let second : Input → Nat := fun input => termShiftState input.2.2 0
  let shiftedFirst : Input → Nat := fun input => termShiftState input.2.1 1
  let shiftedSecond : Input → Nat := fun input => termShiftState input.2.2 1
  let shiftedArgs : Input → Nat := fun input => termShiftState input.2.2 2
  let shiftedPair : Input → Nat := fun input => termShiftState input.2.2 3
  let shiftedCall : Input → Nat := fun input => termShiftState input.2.2 4
  have fromLeft (slot : Nat) : Primrec (fun input : Input =>
      termShiftState input.2.1 slot) :=
    termShiftState_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const slot)
  have fromRight (slot : Nat) : Primrec (fun input : Input =>
      termShiftState input.2.2 slot) :=
    termShiftState_primrec.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.const slot)
  have firstPr : Primrec first := fromLeft 0
  have secondPr : Primrec second := fromRight 0
  have shiftedFirstPr : Primrec shiftedFirst := fromLeft 1
  have shiftedSecondPr : Primrec shiftedSecond := fromRight 1
  have shiftedArgsPr : Primrec shiftedArgs := fromRight 2
  have shiftedPairPr : Primrec shiftedPair := fromRight 3
  have shiftedCallPr : Primrec shiftedCall := fromRight 4
  let original : Input → Nat := fun input => cantorRawNodeCode (first input) (second input)
  let successor : Input → Nat := fun input =>
    cantorRawNodeCode (first input) (shiftedSecond input)
  let binary : Input → Nat := fun input =>
    cantorRawNodeCode (first input) (shiftedPair input)
  let call : Input → Nat := fun input =>
    cantorRawNodeCode (first input) (shiftedCall input)
  let arguments : Input → Nat := fun input =>
    cantorRawNodeCode (shiftedFirst input) (shiftedArgs input)
  let pair : Input → Nat := fun input =>
    cantorRawNodeCode (shiftedFirst input) (shiftedSecond input)
  let functionArguments : Input → Nat := fun input =>
    cantorRawNodeCode (first input) (shiftedArgs input)
  have originalPr : Primrec original :=
    cantorRawNodeCode_primrec.comp firstPr secondPr
  have successorPr : Primrec successor :=
    cantorRawNodeCode_primrec.comp firstPr shiftedSecondPr
  have binaryPr : Primrec binary :=
    cantorRawNodeCode_primrec.comp firstPr shiftedPairPr
  have callPr : Primrec call :=
    cantorRawNodeCode_primrec.comp firstPr shiftedCallPr
  have argumentsPr : Primrec arguments :=
    cantorRawNodeCode_primrec.comp shiftedFirstPr shiftedArgsPr
  have pairPr : Primrec pair :=
    cantorRawNodeCode_primrec.comp shiftedFirstPr shiftedSecondPr
  have functionArgumentsPr : Primrec functionArguments :=
    cantorRawNodeCode_primrec.comp firstPr shiftedArgsPr
  have boundPr : Primrec (fun input : Input =>
      cantorBoundShiftCode input.1 (second input / 2)) :=
    cantorBoundShiftCode_primrec.comp Primrec.fst
      (Primrec.nat_div.comp secondPr (Primrec.const 2))
  have isBound : PrimrecPred (fun input : Input =>
      first input = 0 ∧ second input % 2 = 0) :=
    (Primrec.eq.comp firstPr (Primrec.const 0)).and
      (Primrec.eq.comp
        (Primrec.nat_mod.comp secondPr (Primrec.const 2))
        (Primrec.const 0))
  have isOne : PrimrecPred (fun input : Input => first input = 2) :=
    Primrec.eq.comp firstPr (Primrec.const 2)
  have isTwo : PrimrecPred (fun input : Input => first input = 4) :=
    Primrec.eq.comp firstPr (Primrec.const 4)
  have isThree : PrimrecPred (fun input : Input => first input = 6) :=
    Primrec.eq.comp firstPr (Primrec.const 6)
  have isFour : PrimrecPred (fun input : Input => first input = 8) :=
    Primrec.eq.comp firstPr (Primrec.const 8)
  let termCode : Input → Nat := fun input =>
    if first input = 0 ∧ second input % 2 = 0 then
      cantorBoundShiftCode input.1 (second input / 2)
    else if first input = 2 then successor input
    else if first input = 4 then binary input
    else if first input = 6 then binary input
    else if first input = 8 then call input
    else original input
  have termCodePr : Primrec termCode :=
    Primrec.ite isBound boundPr
      (Primrec.ite isOne successorPr
        (Primrec.ite isTwo binaryPr
          (Primrec.ite isThree binaryPr
            (Primrec.ite isFour callPr originalPr))))
  have fields : Primrec (fun input : Input =>
      [original input, termCode input, arguments input,
        pair input, functionArguments input]) :=
    Primrec.list_cons.comp originalPr
      (Primrec.list_cons.comp termCodePr
        (Primrec.list_cons.comp argumentsPr
          (Primrec.list_cons.comp pairPr
            (Primrec.list_cons.comp functionArgumentsPr
              (Primrec.const [])))))
  exact fields.of_eq (fun _ => rfl)

def cantorTermShiftRaw (cutoff number : Nat) : Option Nat :=
  if cantorTermValid number then
    some (termShiftState
      (cantorListFoldNumeric termShiftLeaf termShiftNode cutoff number) 1)
  else none

theorem cantorTermShiftRaw_primrec : Primrec₂ cantorTermShiftRaw := by
  have folded : Primrec (fun input : Nat × Nat =>
      cantorListFoldNumeric termShiftLeaf termShiftNode input.1 input.2) :=
    cantorListFoldNumeric_primrec _ _
      termShiftLeaf_primrec termShiftNode_primrec
  have result : Primrec (fun input : Nat × Nat =>
      termShiftState
        (cantorListFoldNumeric termShiftLeaf termShiftNode input.1 input.2) 1) :=
    termShiftState_primrec.comp folded (Primrec.const 1)
  have valid : PrimrecPred (fun input : Nat × Nat =>
      cantorTermValid input.2 = true) :=
    Primrec.eq.comp (cantorTermValid_primrec.comp Primrec.snd)
      (Primrec.const true)
  exact (Primrec.ite valid (Primrec.option_some_iff.mpr result)
    (Primrec.const none)).to₂.of_eq (fun _ _ => rfl)

theorem cantorTermShiftRaw_invalid (cutoff number : Nat)
    (invalid : Term.ofTree (cantorTreeOf number) = none) :
    cantorTermShiftRaw cutoff number = none := by
  simp [cantorTermShiftRaw, cantorTermValid_correct, invalid]

private def termTreeFold (cutoff : Nat) (tree : Tree) : List Nat :=
  cantorListTreeFold termShiftLeaf termShiftNode cutoff tree

private theorem termTreeFold_code (cutoff : Nat) (tree : Tree) :
    termShiftState (termTreeFold cutoff tree) 0 = cantorTreeCode tree := by
  induction tree with
  | leaf value =>
      simp [termTreeFold, cantorListTreeFold, termShiftLeaf,
        termShiftState, cantorTreeCode]
  | node first second firstHypothesis secondHypothesis =>
      change cantorRawNodeCode (termShiftState (termTreeFold cutoff first) 0)
        (termShiftState (termTreeFold cutoff second) 0) =
          cantorTreeCode (.node first second)
      rw [firstHypothesis, secondHypothesis]
      rfl

mutual
theorem termTreeFold_shift (cutoff : Nat) (term : Term) :
    termShiftState (termTreeFold cutoff term.toTree) 1 =
      cantorTreeCode (cantorTermShiftAt cutoff term).toTree := by
  cases term with
  | bound index =>
      change termShiftState
        (termTreeFold cutoff (.node (.leaf 0) (.leaf index))) 1 =
        cantorTreeCode (.node (.leaf 0)
          (.leaf (cantorShiftIndex cutoff index)))
      simp [termTreeFold, cantorListTreeFold, termShiftNode, termShiftLeaf,
        termShiftState, cantorBoundShiftCode, cantorRawNodeCode, cantorTreeCode]
  | zero => rfl
  | successor inner =>
      have innerResult := termTreeFold_shift cutoff inner
      change cantorRawNodeCode 2
        (termShiftState (termTreeFold cutoff inner.toTree) 1) =
          cantorTreeCode (cantorTermShiftAt cutoff (.successor inner)).toTree
      rw [innerResult]
      rfl
  | add first second =>
      have leftResult := termTreeFold_shift cutoff first
      have rightResult := termTreeFold_shift cutoff second
      change cantorRawNodeCode 4 (cantorRawNodeCode
        (termShiftState (termTreeFold cutoff first.toTree) 1)
        (termShiftState (termTreeFold cutoff second.toTree) 1)) =
          cantorTreeCode (cantorTermShiftAt cutoff (.add first second)).toTree
      rw [leftResult, rightResult]
      rfl
  | multiply first second =>
      have leftResult := termTreeFold_shift cutoff first
      have rightResult := termTreeFold_shift cutoff second
      change cantorRawNodeCode 6 (cantorRawNodeCode
        (termShiftState (termTreeFold cutoff first.toTree) 1)
        (termShiftState (termTreeFold cutoff second.toTree) 1)) =
          cantorTreeCode (cantorTermShiftAt cutoff (.multiply first second)).toTree
      rw [leftResult, rightResult]
      rfl
  | call function arguments =>
      have argsResult := argsTreeFold_shift cutoff arguments
      have functionResult := termTreeFold_code cutoff function.toTree
      change cantorRawNodeCode 8 (cantorRawNodeCode
        (termShiftState (termTreeFold cutoff function.toTree) 0)
        (termShiftState (termTreeFold cutoff arguments.toTree) 2)) =
          cantorTreeCode (cantorTermShiftAt cutoff (.call function arguments)).toTree
      rw [functionResult, argsResult]
      rfl

theorem argsTreeFold_shift (cutoff : Nat) (arguments : TermArgs) :
    termShiftState (termTreeFold cutoff arguments.toTree) 2 =
      cantorTreeCode (arguments.substitute
        (fun index => .bound (cantorShiftIndex cutoff index))).toTree := by
  cases arguments with
  | nil => rfl
  | cons head tail =>
      have headResult := termTreeFold_shift cutoff head
      have tailResult := argsTreeFold_shift cutoff tail
      change cantorRawNodeCode
        (termShiftState (termTreeFold cutoff head.toTree) 1)
        (termShiftState (termTreeFold cutoff tail.toTree) 2) =
          cantorTreeCode ((.cons head tail : TermArgs).substitute
            (fun index => .bound (cantorShiftIndex cutoff index))).toTree
      rw [headResult, tailResult]
      rfl
end

theorem cantorTermShiftRaw_code (cutoff : Nat) (term : Term) :
    cantorTermShiftRaw cutoff (cantorTreeCode term.toTree) =
      some (cantorTreeCode (cantorTermShiftAt cutoff term).toTree) := by
  have valid : cantorTermValid (cantorTreeCode term.toTree) = true := by
    rw [cantorTermValid_correct, cantorTreeOf_code, Term.ofTree_toTree]
    rfl
  simp only [cantorTermShiftRaw, valid, ite_true]
  rw [cantorListFoldNumeric_correct, cantorTreeOf_code]
  exact congrArg some (termTreeFold_shift cutoff term)

theorem cantorTermShiftRaw_isSome (cutoff number : Nat) :
    (cantorTermShiftRaw cutoff number).isSome =
      (Term.ofTree (cantorTreeOf number)).isSome := by
  cases decoded : Term.ofTree (cantorTreeOf number) <;>
    simp [cantorTermShiftRaw, cantorTermValid_correct, decoded]

theorem cantorTermShiftRaw_correct_of_tree (cutoff number : Nat)
    (term : Term) (tree : cantorTreeOf number = term.toTree) :
    cantorTermShiftRaw cutoff number =
      some (cantorTreeCode (cantorTermShiftAt cutoff term).toTree) := by
  have code : number = cantorTreeCode term.toTree := by
    rw [← tree, cantorTreeCode_of]
  rw [code]
  exact cantorTermShiftRaw_code cutoff term

theorem cantorTermShiftRaw_zero (term : Term) :
    cantorTermShiftRaw 0 (cantorTreeCode term.toTree) =
      some (cantorTreeCode term.shift.toTree) := by
  simpa only [cantorTermShiftAt_zero] using cantorTermShiftRaw_code 0 term

#guard cantorBoundShiftCode 0 0 == 11
#guard cantorBoundShiftCode 1 0 == 1
#guard cantorTermShiftRaw 0 1 == some 11
#guard cantorTermShiftRaw 1 1 == some 1
#guard cantorTermShiftRaw 0 2 == none

#print axioms cantorShiftIndex_primrec
#print axioms cantorRawNodeCode_primrec
#print axioms cantorBoundShiftCode_correct
#print axioms cantorBoundShiftCode_primrec
#print axioms cantorTermShiftRaw_invalid
#print axioms cantorTermShiftRaw_primrec
#print axioms termTreeFold_shift
#print axioms argsTreeFold_shift
#print axioms cantorTermShiftRaw_code
#print axioms cantorTermShiftRaw_isSome
#print axioms cantorTermShiftRaw_correct_of_tree
#print axioms cantorTermShiftRaw_zero

end Kafes.Aritmetik
