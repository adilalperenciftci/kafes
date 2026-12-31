import Aritmetik.CantorKatla
import Aritmetik.CantorAksiyomPR
import Aritmetik.AgacIlkel

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

def cantorProofState : Option Proof → Nat
  | none => 0
  | some proof => cantorConclusionCode proof.conclusion + 1

def cantorModusPonensState (first second : Nat) : Nat :=
  if first = 0 then 0
  else if second = 0 then 0
  else cantorModusPonensCode (first - 1) (second - 1) + 1

def cantorUniversalState (inner : Nat) : Nat :=
  if inner = 0 then 0 else cantorUniversalCode (inner - 1) + 1

theorem cantorModusPonensState_correct (first second : Option Proof) :
    cantorModusPonensState (cantorProofState first) (cantorProofState second) =
      match first, second with
      | some first, some second =>
          cantorProofState (some (.modusPonens first second))
      | _, _ => 0 := by
  cases first with
  | none => rfl
  | some first =>
      cases second with
      | none => simp [cantorModusPonensState, cantorProofState]
      | some second =>
          simp only [cantorProofState, cantorModusPonensState,
            Nat.add_eq_zero_iff, reduceCtorEq, and_false, ↓reduceIte,
            Nat.add_sub_cancel_right]
          rw [cantorModusPonensCode_correct]
          rfl

theorem cantorUniversalState_correct (inner : Option Proof) :
    cantorUniversalState (cantorProofState inner) =
      match inner with
      | none => 0
      | some proof => cantorProofState (some (.universal proof)) := by
  cases inner with
  | none => rfl
  | some proof =>
      simp only [cantorProofState, cantorUniversalState,
        Nat.add_eq_zero_iff, reduceCtorEq, and_false, ↓reduceIte,
        Nat.add_sub_cancel_right]
      rw [cantorUniversalCode_correct]
      rfl

theorem cantorModusPonensState_primrec : Primrec₂ cantorModusPonensState := by
  have firstPrevious : Primrec (fun input : Nat × Nat => input.1 - 1) :=
    Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
  have secondPrevious : Primrec (fun input : Nat × Nat => input.2 - 1) :=
    Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)
  have result : Primrec (fun input : Nat × Nat =>
      cantorModusPonensCode (input.1 - 1) (input.2 - 1) + 1) :=
    Primrec.succ.comp
      (cantorModusPonensCode_primrec.comp firstPrevious secondPrevious)
  have firstZero : PrimrecPred (fun input : Nat × Nat => input.1 = 0) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have secondZero : PrimrecPred (fun input : Nat × Nat => input.2 = 0) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 0)
  exact ((Primrec.ite firstZero (Primrec.const 0)
    (Primrec.ite secondZero (Primrec.const 0) result)).to₂).of_eq
      (fun _ _ => rfl)

theorem cantorUniversalState_primrec : Primrec cantorUniversalState := by
  have previous : Primrec (fun inner : Nat => inner - 1) :=
    Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  have result : Primrec (fun inner : Nat =>
      cantorUniversalCode (inner - 1) + 1) :=
    Primrec.succ.comp (cantorUniversalCode_primrec.comp previous)
  have zero : PrimrecPred (fun inner : Nat => inner = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  exact (Primrec.ite zero (Primrec.const 0) result).of_eq (fun _ => rfl)

def cantorAxiomState (bodyCode : Nat) : Nat :=
  match AxiomCode.ofTree (cantorTreeOf bodyCode) with
  | none => 0
  | some code => code.formula.cantorCode + 2

theorem cantorAxiomState_correct (body : Tree) :
    cantorAxiomState (cantorTreeCode body) =
      cantorProofState ((AxiomCode.ofTree body).map Proof.fromAxiom) := by
  simp only [cantorAxiomState, cantorTreeOf_code]
  cases AxiomCode.ofTree body <;> rfl

def cantorPackedState (raw own first second : Nat) : Nat :=
  Kafes.Sayi.pair raw (Kafes.Sayi.pair own (Kafes.Sayi.pair first second))

def cantorPackedRaw (state : Nat) : Nat := Kafes.Sayi.left state
def cantorPackedOwn (state : Nat) : Nat :=
  Kafes.Sayi.left (Kafes.Sayi.right state)
def cantorPackedFirst (state : Nat) : Nat :=
  Kafes.Sayi.left (Kafes.Sayi.right (Kafes.Sayi.right state))
def cantorPackedSecond (state : Nat) : Nat :=
  Kafes.Sayi.right (Kafes.Sayi.right (Kafes.Sayi.right state))

theorem cantorPackedRaw_pack (raw own first second : Nat) :
    cantorPackedRaw (cantorPackedState raw own first second) = raw := by
  simp [cantorPackedRaw, cantorPackedState, (Kafes.Sayi.unpair _ _).1]

theorem cantorPackedOwn_pack (raw own first second : Nat) :
    cantorPackedOwn (cantorPackedState raw own first second) = own := by
  simp [cantorPackedOwn, cantorPackedState, (Kafes.Sayi.unpair _ _).1,
    (Kafes.Sayi.unpair _ _).2]

theorem cantorPackedFirst_pack (raw own first second : Nat) :
    cantorPackedFirst (cantorPackedState raw own first second) = first := by
  simp [cantorPackedFirst, cantorPackedState, (Kafes.Sayi.unpair _ _).1,
    (Kafes.Sayi.unpair _ _).2]

theorem cantorPackedSecond_pack (raw own first second : Nat) :
    cantorPackedSecond (cantorPackedState raw own first second) = second := by
  simp [cantorPackedSecond, cantorPackedState, (Kafes.Sayi.unpair _ _).2]

theorem cantorPackedState_primrec₂
    (raw own first second : Nat → Nat → Nat)
    (rawPrimitive : Primrec₂ raw) (ownPrimitive : Primrec₂ own)
    (firstPrimitive : Primrec₂ first) (secondPrimitive : Primrec₂ second) :
    Primrec₂ (fun left right =>
      cantorPackedState (raw left right) (own left right)
        (first left right) (second left right)) := by
  have children : Primrec₂ (fun left right =>
      Kafes.Sayi.pair (first left right) (second left right)) :=
    sayi_pair_primrec.comp₂ firstPrimitive secondPrimitive
  have conclusion : Primrec₂ (fun left right =>
      Kafes.Sayi.pair (own left right)
        (Kafes.Sayi.pair (first left right) (second left right))) :=
    sayi_pair_primrec.comp₂ ownPrimitive children
  exact (sayi_pair_primrec.comp₂ rawPrimitive conclusion).of_eq
    (fun _ _ => rfl)

theorem cantorPackedRaw_primrec : Primrec cantorPackedRaw :=
  sayi_left_primrec.of_eq (fun _ => rfl)

theorem cantorPackedOwn_primrec : Primrec cantorPackedOwn :=
  (sayi_left_primrec.comp sayi_right_primrec).of_eq (fun _ => rfl)

theorem cantorPackedFirst_primrec : Primrec cantorPackedFirst :=
  (sayi_left_primrec.comp
    (sayi_right_primrec.comp sayi_right_primrec)).of_eq (fun _ => rfl)

theorem cantorPackedSecond_primrec : Primrec cantorPackedSecond :=
  (sayi_right_primrec.comp
    (sayi_right_primrec.comp sayi_right_primrec)).of_eq (fun _ => rfl)

def cantorProofFoldLeaf (value : Nat) : Nat :=
  cantorPackedState (2 * value) 0 0 0

theorem cantorProofFoldLeaf_primrec : Primrec cantorProofFoldLeaf := by
  have raw : Primrec (fun value : Nat => 2 * value) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  exact (sayi_pair_primrec.comp raw
    (Primrec.const (Kafes.Sayi.pair 0 (Kafes.Sayi.pair 0 0)))).of_eq
      (fun _ => rfl)

def cantorProofNodeResult (first second : Nat) : Nat :=
  let firstCode := cantorPackedRaw first
  let secondCode := cantorPackedRaw second
  if firstCode = 0 then cantorAxiomState secondCode
  else if firstCode = 2 then
    if secondCode % 2 = 0 then 0
    else cantorModusPonensState
      (cantorPackedFirst second) (cantorPackedSecond second)
  else if firstCode = 4 then cantorUniversalState (cantorPackedOwn second)
  else 0

def cantorProofFoldNode (first second : Nat) : Nat :=
  cantorPackedState
    (2 * cantorPair (cantorPackedRaw first) (cantorPackedRaw second) + 1)
    (cantorProofNodeResult first second)
    (cantorPackedOwn first) (cantorPackedOwn second)

theorem cantorProofNodeResult_primrec
    (axiomPrimitive : Primrec cantorAxiomState) :
    Primrec₂ cantorProofNodeResult := by
  have firstRaw : Primrec (fun input : Nat × Nat =>
      cantorPackedRaw input.1) :=
    cantorPackedRaw_primrec.comp Primrec.fst
  have secondRaw : Primrec (fun input : Nat × Nat =>
      cantorPackedRaw input.2) :=
    cantorPackedRaw_primrec.comp Primrec.snd
  have firstZero : PrimrecPred (fun input : Nat × Nat =>
      cantorPackedRaw input.1 = 0) :=
    Primrec.eq.comp firstRaw (Primrec.const 0)
  have firstOne : PrimrecPred (fun input : Nat × Nat =>
      cantorPackedRaw input.1 = 2) :=
    Primrec.eq.comp firstRaw (Primrec.const 2)
  have firstTwo : PrimrecPred (fun input : Nat × Nat =>
      cantorPackedRaw input.1 = 4) :=
    Primrec.eq.comp firstRaw (Primrec.const 4)
  have secondEven : PrimrecPred (fun input : Nat × Nat =>
      cantorPackedRaw input.2 % 2 = 0) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp secondRaw (Primrec.const 2)) (Primrec.const 0)
  have axiomResult : Primrec (fun input : Nat × Nat =>
      cantorAxiomState (cantorPackedRaw input.2)) :=
    axiomPrimitive.comp secondRaw
  have mpResult : Primrec (fun input : Nat × Nat =>
      cantorModusPonensState
        (cantorPackedFirst input.2) (cantorPackedSecond input.2)) :=
    cantorModusPonensState_primrec.comp
      (cantorPackedFirst_primrec.comp Primrec.snd)
      (cantorPackedSecond_primrec.comp Primrec.snd)
  have universalResult : Primrec (fun input : Nat × Nat =>
      cantorUniversalState (cantorPackedOwn input.2)) :=
    cantorUniversalState_primrec.comp
      (cantorPackedOwn_primrec.comp Primrec.snd)
  exact ((Primrec.ite firstZero axiomResult
    (Primrec.ite firstOne
      (Primrec.ite secondEven (Primrec.const 0) mpResult)
      (Primrec.ite firstTwo universalResult (Primrec.const 0)))).to₂).of_eq
        (fun _ _ => rfl)

theorem cantorProofFoldNode_primrec
    (axiomPrimitive : Primrec cantorAxiomState) :
    Primrec₂ cantorProofFoldNode := by
  have firstRaw : Primrec₂ (fun first (_ : Nat) => cantorPackedRaw first) :=
    cantorPackedRaw_primrec.comp₂ Primrec₂.left
  have secondRaw : Primrec₂ (fun (_ : Nat) second => cantorPackedRaw second) :=
    cantorPackedRaw_primrec.comp₂ Primrec₂.right
  have paired : Primrec₂ (fun first second =>
      cantorPair (cantorPackedRaw first) (cantorPackedRaw second)) :=
    cantorPair_primrec.comp₂ firstRaw secondRaw
  have raw : Primrec₂ (fun first second =>
      2 * cantorPair (cantorPackedRaw first) (cantorPackedRaw second) + 1) :=
    (Primrec.succ.comp₂
      (Primrec.nat_mul.comp₂ (Primrec₂.const 2) paired)).of_eq
        (fun _ _ => rfl)
  have own : Primrec₂ cantorProofNodeResult :=
    cantorProofNodeResult_primrec axiomPrimitive
  have firstChild : Primrec₂ (fun first (_ : Nat) =>
      cantorPackedOwn first) :=
    cantorPackedOwn_primrec.comp₂ Primrec₂.left
  have secondChild : Primrec₂ (fun (_ : Nat) second =>
      cantorPackedOwn second) :=
    cantorPackedOwn_primrec.comp₂ Primrec₂.right
  exact (cantorPackedState_primrec₂ _ _ _ _ raw own firstChild secondChild).of_eq
    (fun _ _ => rfl)

def cantorFirstSubState : Tree → Nat
  | .leaf _ => 0
  | .node first _ => cantorProofState (Proof.ofTree first)

def cantorSecondSubState : Tree → Nat
  | .leaf _ => 0
  | .node _ second => cantorProofState (Proof.ofTree second)

theorem cantorProofNodeResult_sound (first second : Tree)
    (firstState secondState : Nat)
    (rawFirst : cantorPackedRaw firstState = cantorTreeCode first)
    (rawSecond : cantorPackedRaw secondState = cantorTreeCode second)
    (ownSecond : cantorPackedOwn secondState = cantorProofState (Proof.ofTree second))
    (firstSecond : cantorPackedFirst secondState = cantorFirstSubState second)
    (secondSecond : cantorPackedSecond secondState = cantorSecondSubState second) :
    cantorProofNodeResult firstState secondState =
      cantorProofState (Proof.ofTree (.node first second)) := by
  cases first with
  | leaf tag =>
      cases tag with
      | zero =>
          simp [cantorProofNodeResult, rawFirst, rawSecond, cantorTreeCode,
            cantorAxiomState_correct, Proof.ofTree, cantorProofState]
      | succ tag =>
          cases tag with
          | zero =>
              cases second with
              | leaf value =>
                  simp [cantorProofNodeResult, rawFirst, rawSecond,
                    cantorTreeCode, Proof.ofTree, cantorProofState]
              | node firstProof secondProof =>
                  simp [cantorProofNodeResult, rawFirst, rawSecond,
                    firstSecond, secondSecond, cantorTreeCode,
                    cantorFirstSubState, cantorSecondSubState,
                    cantorModusPonensState_correct, Proof.ofTree]
                  cases Proof.ofTree firstProof <;>
                    cases Proof.ofTree secondProof <;> rfl
          | succ tag =>
              cases tag with
              | zero =>
                  simp [cantorProofNodeResult, rawFirst,
                    ownSecond, cantorTreeCode, Proof.ofTree,
                    cantorUniversalState_correct]
                  cases Proof.ofTree second <;> rfl
              | succ tag =>
                  have notFour : 2 * (tag + 1 + 1 + 1) ≠ 4 := by omega
                  simp [cantorProofNodeResult, rawFirst, cantorTreeCode,
                    Proof.ofTree, cantorProofState, notFour]
  | node head tail =>
      have notOne : 2 * cantorPair (cantorTreeCode head)
          (cantorTreeCode tail) ≠ 1 := by omega
      have notThree : 2 * cantorPair (cantorTreeCode head)
          (cantorTreeCode tail) ≠ 3 := by omega
      simp [cantorProofNodeResult, rawFirst, cantorTreeCode,
        Proof.ofTree, cantorProofState, notOne, notThree]

theorem cantorProofTreeFold_correct (tree : Tree) :
    let folded := cantorTreeFold cantorProofFoldLeaf cantorProofFoldNode tree
    cantorPackedRaw folded = cantorTreeCode tree ∧
      cantorPackedOwn folded = cantorProofState (Proof.ofTree tree) ∧
      cantorPackedFirst folded = cantorFirstSubState tree ∧
      cantorPackedSecond folded = cantorSecondSubState tree := by
  induction tree with
  | leaf value =>
      simp [cantorTreeFold, cantorProofFoldLeaf, cantorPackedRaw_pack,
        cantorPackedOwn_pack, cantorPackedFirst_pack, cantorPackedSecond_pack,
        cantorTreeCode, cantorProofState, Proof.ofTree,
        cantorFirstSubState, cantorSecondSubState]
  | node first second firstHypothesis secondHypothesis =>
      obtain ⟨firstRaw, firstOwn, _, _⟩ := firstHypothesis
      obtain ⟨secondRaw, secondOwn, secondFirst, secondSecond⟩ :=
        secondHypothesis
      constructor
      · simp [cantorTreeFold, cantorProofFoldNode,
          cantorPackedRaw_pack, firstRaw, secondRaw, cantorTreeCode]
      constructor
      · simpa [cantorTreeFold, cantorProofFoldNode,
          cantorPackedOwn_pack] using
            (cantorProofNodeResult_sound first second
              (cantorTreeFold cantorProofFoldLeaf cantorProofFoldNode first)
              (cantorTreeFold cantorProofFoldLeaf cantorProofFoldNode second)
              firstRaw secondRaw secondOwn secondFirst secondSecond)
      constructor
      · simpa [cantorTreeFold, cantorProofFoldNode,
          cantorPackedFirst_pack, cantorFirstSubState] using firstOwn
      · simpa [cantorTreeFold, cantorProofFoldNode,
          cantorPackedSecond_pack, cantorSecondSubState] using secondOwn

theorem cantorProofState_correct (proof : Option Proof) :
    (if cantorProofState proof < 2 then 0 else cantorProofState proof - 1) =
      cantorConclusionCode (proof.bind Proof.conclusion) := by
  cases proof with
  | none => rfl
  | some proof =>
      cases concluded : proof.conclusion with
      | none => simp [cantorProofState, cantorConclusionCode, concluded]
      | some formula =>
          simp [cantorProofState, cantorConclusionCode, concluded]

def cantorProofConclusionNumeric (number : Nat) : Nat :=
  let folded := cantorFoldNumeric cantorProofFoldLeaf cantorProofFoldNode number
  if cantorPackedOwn folded < 2 then 0 else cantorPackedOwn folded - 1

theorem cantorProofConclusionNumeric_correct (number : Nat) :
    cantorProofConclusionNumeric number = cantorProofConclusionCode number := by
  unfold cantorProofConclusionNumeric
  rw [cantorFoldNumeric_correct]
  dsimp only []
  rw [(cantorProofTreeFold_correct (cantorTreeOf number)).2.1]
  rw [cantorProofState_correct]
  rfl

theorem cantorProofConclusionNumeric_primrec_of_axiom
    (axiomPrimitive : Primrec cantorAxiomState) :
    Primrec cantorProofConclusionNumeric := by
  have folded : Primrec (cantorFoldNumeric
      cantorProofFoldLeaf cantorProofFoldNode) :=
    cantorFoldNumeric_primrec cantorProofFoldLeaf cantorProofFoldNode
      cantorProofFoldLeaf_primrec
      (cantorProofFoldNode_primrec axiomPrimitive)
  have own : Primrec (fun number : Nat =>
      cantorPackedOwn (cantorFoldNumeric
        cantorProofFoldLeaf cantorProofFoldNode number)) :=
    cantorPackedOwn_primrec.comp folded
  have small : PrimrecPred (fun number : Nat =>
      cantorPackedOwn (cantorFoldNumeric
        cantorProofFoldLeaf cantorProofFoldNode number) < 2) :=
    Primrec.nat_lt.comp own (Primrec.const 2)
  have previous : Primrec (fun number : Nat =>
      cantorPackedOwn (cantorFoldNumeric
        cantorProofFoldLeaf cantorProofFoldNode number) - 1) :=
    Primrec.nat_sub.comp own (Primrec.const 1)
  exact (Primrec.ite small (Primrec.const 0) previous).of_eq (fun _ => rfl)

theorem cantorProofConclusionCode_primrec_of_axiom
    (axiomPrimitive : Primrec cantorAxiomState) :
    Primrec cantorProofConclusionCode :=
  (cantorProofConclusionNumeric_primrec_of_axiom axiomPrimitive).of_eq
    cantorProofConclusionNumeric_correct

def cantorAxiomBodyProofCode (bodyCode : Nat) : Nat :=
  2 * cantorPair 0 bodyCode + 1

theorem cantorAxiomBodyProofCode_primrec : Primrec cantorAxiomBodyProofCode := by
  have paired : Primrec (fun bodyCode : Nat => cantorPair 0 bodyCode) :=
    cantorPair_primrec.comp (Primrec.const 0) Primrec.id
  exact (Primrec.succ.comp
    (Primrec.nat_mul.comp (Primrec.const 2) paired)).of_eq (fun _ => rfl)

theorem cantorAxiomBodyProofCode_decode (bodyCode : Nat) :
    Proof.cantorDecode (cantorAxiomBodyProofCode bodyCode) =
      (AxiomCode.ofTree (cantorTreeOf bodyCode)).map Proof.fromAxiom := by
  have encoded : cantorAxiomBodyProofCode bodyCode =
      cantorTreeCode (.node (.leaf 0) (cantorTreeOf bodyCode)) := by
    simp [cantorAxiomBodyProofCode, cantorTreeCode, cantorTreeCode_of]
  change Proof.ofTree (cantorTreeOf (cantorAxiomBodyProofCode bodyCode)) =
    (AxiomCode.ofTree (cantorTreeOf bodyCode)).map Proof.fromAxiom
  rw [encoded, cantorTreeOf_code]
  rfl

theorem cantorProofConclusionNumeric_reject (number : Nat)
    (invalid : Proof.cantorDecode number = none) :
    cantorProofConclusionNumeric number = 0 := by
  simp [cantorProofConclusionNumeric_correct, cantorProofConclusionCode,
    invalid, cantorConclusionCode]

theorem cantorProofConclusionNumeric_axiom_reject (bodyCode : Nat)
    (invalid : AxiomCode.ofTree (cantorTreeOf bodyCode) = none) :
    cantorProofConclusionNumeric (cantorAxiomBodyProofCode bodyCode) = 0 := by
  apply cantorProofConclusionNumeric_reject
  rw [cantorAxiomBodyProofCode_decode, invalid]
  rfl

theorem cantorProofConclusionNumeric_axiom_valid (bodyCode : Nat)
    (code : AxiomCode)
    (valid : AxiomCode.ofTree (cantorTreeOf bodyCode) = some code) :
    cantorProofConclusionNumeric (cantorAxiomBodyProofCode bodyCode) =
      code.formula.cantorCode + 1 := by
  simp [cantorProofConclusionNumeric_correct, cantorProofConclusionCode,
    cantorAxiomBodyProofCode_decode, valid, Proof.conclusion, cantorConclusionCode]

theorem cantorAxiomState_from_conclusion (bodyCode : Nat) :
    cantorAxiomState bodyCode =
      let conclusion := cantorProofConclusionCode (cantorAxiomBodyProofCode bodyCode)
      if conclusion = 0 then 0 else conclusion + 1 := by
  rw [cantorProofConclusionCode, cantorAxiomBodyProofCode_decode]
  cases decoded : AxiomCode.ofTree (cantorTreeOf bodyCode) with
  | none => simp [cantorAxiomState, decoded, cantorConclusionCode]
  | some code =>
      simp [cantorAxiomState, decoded, cantorConclusionCode, Proof.conclusion]

theorem cantorAxiomState_primrec_of_conclusion
    (conclusionPrimitive : Primrec cantorProofConclusionCode) :
    Primrec cantorAxiomState := by
  have result : Primrec (fun bodyCode : Nat =>
      cantorProofConclusionCode (cantorAxiomBodyProofCode bodyCode)) :=
    conclusionPrimitive.comp cantorAxiomBodyProofCode_primrec
  have empty : PrimrecPred (fun bodyCode : Nat =>
      cantorProofConclusionCode (cantorAxiomBodyProofCode bodyCode) = 0) :=
    Primrec.eq.comp result (Primrec.const 0)
  have shifted : Primrec (fun bodyCode : Nat =>
      cantorProofConclusionCode (cantorAxiomBodyProofCode bodyCode) + 1) :=
    Primrec.succ.comp result
  exact (Primrec.ite empty (Primrec.const 0) shifted).of_eq
    (fun bodyCode => (cantorAxiomState_from_conclusion bodyCode).symm)

theorem cantorAxiomState_primrec_iff_conclusion :
    Primrec cantorAxiomState ↔ Primrec cantorProofConclusionCode :=
  ⟨cantorProofConclusionCode_primrec_of_axiom,
    cantorAxiomState_primrec_of_conclusion⟩

theorem chkCantor_primrec_of_axiom
    (axiomPrimitive : Primrec cantorAxiomState) :
    Primrec₂ chkCantor :=
  chkCantor_primrec_of_conclusion
    (cantorProofConclusionCode_primrec_of_axiom axiomPrimitive)

#guard decide (Formula.ofTree (cantorTreeOf 2) = none)
#guard decide (Proof.ofTree (cantorTreeOf 7) = none)
#guard cantorProofConclusionCode 7 == 0
#guard cantorProofConclusionNumeric 7 == 0
#guard cantorProofConclusionNumeric 11 == 0
#guard cantorAxiomState 2 == 0
#guard decide (AxiomCode.ofTree (cantorTreeOf 71) = none)
#guard cantorAxiomState 71 == 0
#guard (Proof.fromAxiom (.weaken .bottom .bottom)).cantorCode == 41
#guard cantorProofConclusionNumeric 41 == 75346
#guard cantorModusPonensCode 106 3 == 1
#guard cantorModusPonensState 0 3 == 0
#guard cantorUniversalState 1 == 1

#print axioms cantorProofConclusionNumeric_correct
#print axioms cantorProofConclusionNumeric_axiom_reject
#print axioms cantorProofConclusionCode_primrec_of_axiom
#print axioms cantorAxiomState_primrec_iff_conclusion
#print axioms chkCantor_primrec_of_axiom

end Kafes.Aritmetik
