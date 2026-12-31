import Aritmetik.CantorKatla
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

private abbrev PRValidityBits := Fin 19 → Bool

private def prLeafBits (value : Nat) : PRValidityBits := fun
  | 0 => true
  | 1 => decide (value = 0)
  | 2 => decide (value = 1)
  | 3 => decide (value = 2)
  | 4 => decide (value = 3)
  | 5 => decide (value = 0)
  | 6 => decide (value = 0)
  | 12 => decide (value = 0)
  | 13 => decide (value = 0)
  | 14 => decide (value = 0)
  | 18 => decide (value = 4)
  | _ => false

private def prLeafBitsNumeric (value : Nat) : PRValidityBits :=
  if value = 0 then prLeafBits 0
  else if value = 1 then prLeafBits 1
  else if value = 2 then prLeafBits 2
  else if value = 3 then prLeafBits 3
  else if value = 4 then prLeafBits 4
  else prLeafBits 5

private def prNodeBits (first second : PRValidityBits) : PRValidityBits := fun
  | 5 => (first 1 && second 0) || (first 2 && second 7) ||
      (first 3 && second 10) || (first 4 && second 11)
  | 6 => first 5 && second 6
  | 7 => first 0 && second 0
  | 8 => first 5 && second 0
  | 9 => first 6 && second 0
  | 10 => first 5 && second 9
  | 11 => first 5 && second 8
  | 12 => (first 1 && second 0) || (first 2 && second 12) ||
      ((first 3 || first 4) && second 15) || (first 18 && second 16)
  | 13 => first 12 && second 13
  | 14 => (first 1 && second 15) || (first 2 && second 17) ||
      (first 3 && second 14)
  | 15 => first 12 && second 12
  | 16 => first 5 && second 13
  | 17 => first 14 && second 14
  | _ => false

private def prTreeBits : Tree → PRValidityBits
  | .leaf value => prLeafBits value
  | .node first second => prNodeBits (prTreeBits first) (prTreeBits second)

private def prBitsCode (bits : PRValidityBits) : Nat :=
  (@Encodable.encode PRValidityBits (@Primcodable.toEncodable PRValidityBits _)) bits

private def prBitsOfCode (number : Nat) : PRValidityBits :=
  ((@Encodable.decode PRValidityBits
    (@Primcodable.toEncodable PRValidityBits _)) number).getD (fun _ => false)

private theorem prBitsOfCode_code (bits : PRValidityBits) :
    prBitsOfCode (prBitsCode bits) = bits := by
  simp [prBitsOfCode, prBitsCode, Encodable.encodek]

private def prFoldLeaf (value : Nat) : Nat :=
  prBitsCode (prLeafBitsNumeric value)

private def prFoldNode (first second : Nat) : Nat :=
  prBitsCode (prNodeBits (prBitsOfCode first) (prBitsOfCode second))

private theorem prLeafBitsNumeric_eq (value : Nat) :
    prLeafBitsNumeric value = prLeafBits value := by
  by_cases zero : value = 0
  · subst value; rfl
  by_cases one : value = 1
  · subst value; rfl
  by_cases two : value = 2
  · subst value; rfl
  by_cases three : value = 3
  · subst value; rfl
  by_cases four : value = 4
  · subst value; rfl
  funext index
  fin_cases index <;>
    simp [prLeafBitsNumeric, prLeafBits, zero, one, two, three, four]

private theorem prBitsOfCode_primrec : Primrec prBitsOfCode := by
  have decoded : Primrec (fun number : Nat =>
      (@Encodable.decode PRValidityBits
        (@Primcodable.toEncodable PRValidityBits _)) number) :=
    Primrec.decode
  exact (Primrec.option_getD.comp decoded
    (Primrec.const (fun _ : Fin 19 => false))).of_eq (fun _ => rfl)

private theorem prFoldLeaf_primrec : Primrec prFoldLeaf := by
  have same (tag : Nat) : PrimrecPred (fun value : Nat => value = tag) :=
    Primrec.eq.comp Primrec.id (Primrec.const tag)
  have step : Primrec (fun value : Nat =>
      if value = 0 then prBitsCode (prLeafBits 0)
      else if value = 1 then prBitsCode (prLeafBits 1)
      else if value = 2 then prBitsCode (prLeafBits 2)
      else if value = 3 then prBitsCode (prLeafBits 3)
      else if value = 4 then prBitsCode (prLeafBits 4)
      else prBitsCode (prLeafBits 5)) :=
    Primrec.ite (same 0) (Primrec.const (prBitsCode (prLeafBits 0)))
      (Primrec.ite (same 1) (Primrec.const (prBitsCode (prLeafBits 1)))
        (Primrec.ite (same 2) (Primrec.const (prBitsCode (prLeafBits 2)))
          (Primrec.ite (same 3) (Primrec.const (prBitsCode (prLeafBits 3)))
            (Primrec.ite (same 4) (Primrec.const (prBitsCode (prLeafBits 4)))
              (Primrec.const (prBitsCode (prLeafBits 5)))))))
  exact step.of_eq (fun value => by
    unfold prFoldLeaf prLeafBitsNumeric
    split_ifs <;> rfl)

private theorem prFoldNode_primrec : Primrec₂ prFoldNode := by
  have finite : Primrec₂ (fun first second : PRValidityBits =>
      prBitsCode (prNodeBits first second)) := Primrec.dom_finite _
  exact (finite.comp₂
    (prBitsOfCode_primrec.comp₂ Primrec₂.left)
    (prBitsOfCode_primrec.comp₂ Primrec₂.right)).of_eq (fun _ _ => rfl)

private theorem prFoldTree_sound (tree : Tree) :
    cantorTreeFold prFoldLeaf prFoldNode tree = prBitsCode (prTreeBits tree) := by
  induction tree with
  | leaf value =>
      simp [cantorTreeFold, prFoldLeaf, prTreeBits, prLeafBitsNumeric_eq]
  | node first second firstHypothesis secondHypothesis =>
      simp [cantorTreeFold, prFoldNode, prTreeBits,
        firstHypothesis, secondHypothesis, prBitsOfCode_code]

private def prExpectedBits (tree : Tree) : PRValidityBits := fun
  | 0 => match tree with | .leaf _ => true | _ => false
  | 1 => match tree with | .leaf 0 => true | _ => false
  | 2 => match tree with | .leaf 1 => true | _ => false
  | 3 => match tree with | .leaf 2 => true | _ => false
  | 4 => match tree with | .leaf 3 => true | _ => false
  | 5 => (PRCode.ofTree tree).isSome
  | 6 => (PRArgs.ofTree tree).isSome
  | 7 => match tree with
      | .node (.leaf _) (.leaf _) => true
      | _ => false
  | 8 => match tree with
      | .node first (.leaf _) => (PRCode.ofTree first).isSome
      | _ => false
  | 9 => match tree with
      | .node first (.leaf _) => (PRArgs.ofTree first).isSome
      | _ => false
  | 10 => match tree with
      | .node first (.node second (.leaf _)) =>
          (PRCode.ofTree first).isSome && (PRArgs.ofTree second).isSome
      | _ => false
  | 11 => match tree with
      | .node first (.node second (.leaf _)) =>
          (PRCode.ofTree first).isSome && (PRCode.ofTree second).isSome
      | _ => false
  | 12 => (Term.ofTree tree).isSome
  | 13 => (TermArgs.ofTree tree).isSome
  | 14 => (Formula.ofTree tree).isSome
  | 15 => match tree with
      | .node first second =>
          (Term.ofTree first).isSome && (Term.ofTree second).isSome
      | _ => false
  | 16 => match tree with
      | .node first second =>
          (PRCode.ofTree first).isSome && (TermArgs.ofTree second).isSome
      | _ => false
  | 17 => match tree with
      | .node first second =>
          (Formula.ofTree first).isSome && (Formula.ofTree second).isSome
      | _ => false
  | 18 => match tree with | .leaf 4 => true | _ => false
  | _ => false

private theorem prLeafBits_expected (value : Nat) :
    prLeafBits value = prExpectedBits (.leaf value) := by
  funext index
  cases value with
  | zero => fin_cases index <;> rfl
  | succ value =>
      cases value with
      | zero => fin_cases index <;> rfl
      | succ value =>
          cases value with
          | zero => fin_cases index <;> rfl
          | succ value =>
              cases value with
              | zero => fin_cases index <;> rfl
              | succ value =>
                  cases value with
                  | zero => fin_cases index <;> rfl
                  | succ value => fin_cases index <;> rfl

private theorem prNodeBits_expected (first second : Tree) :
    prNodeBits (prExpectedBits first) (prExpectedBits second) =
      prExpectedBits (.node first second) := by
  funext index
  fin_cases index
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases first with
    | node _ _ => simp [prNodeBits, prExpectedBits, PRCode.ofTree]
    | leaf tag =>
        cases tag with
        | zero => cases second <;>
            simp [prNodeBits, prExpectedBits, PRCode.ofTree]
        | succ tag =>
            cases tag with
            | zero =>
                cases second with
                | leaf _ => simp [prNodeBits, prExpectedBits, PRCode.ofTree]
                | node left right =>
                    cases left <;> cases right <;>
                      simp [prNodeBits, prExpectedBits, PRCode.ofTree]
            | succ tag =>
                cases tag with
                | zero =>
                    cases second with
                    | leaf _ => simp [prNodeBits, prExpectedBits, PRCode.ofTree]
                    | node left right =>
                        cases right with
                        | leaf _ => simp [prNodeBits, prExpectedBits, PRCode.ofTree]
                        | node inner arity =>
                            cases arity with
                            | node _ _ => simp [prNodeBits, prExpectedBits, PRCode.ofTree]
                            | leaf _ =>
                                cases code : PRCode.ofTree left <;>
                                  cases args : PRArgs.ofTree inner <;>
                                    simp [prNodeBits, prExpectedBits, PRCode.ofTree,
                                      code, args]
                | succ tag =>
                    cases tag with
                    | zero =>
                        cases second with
                        | leaf _ => simp [prNodeBits, prExpectedBits, PRCode.ofTree]
                        | node left right =>
                            cases right with
                            | leaf _ => simp [prNodeBits, prExpectedBits, PRCode.ofTree]
                            | node inner arity =>
                                cases arity with
                                | node _ _ => simp [prNodeBits, prExpectedBits, PRCode.ofTree]
                                | leaf _ =>
                                    cases base : PRCode.ofTree left <;>
                                      cases step : PRCode.ofTree inner <;>
                                        simp [prNodeBits, prExpectedBits, PRCode.ofTree,
                                          base, step]
                    | succ tag => cases second <;>
                        simp [prNodeBits, prExpectedBits, PRCode.ofTree]
  · cases code : PRCode.ofTree first <;>
      cases args : PRArgs.ofTree second <;>
        simp [prNodeBits, prExpectedBits, PRArgs.ofTree, code, args]
  · cases first <;> cases second <;> simp [prNodeBits, prExpectedBits]
  · cases second <;> simp [prNodeBits, prExpectedBits]
  · cases second <;> simp [prNodeBits, prExpectedBits]
  · cases second with
    | leaf _ => simp [prNodeBits, prExpectedBits]
    | node left right => cases right <;> simp [prNodeBits, prExpectedBits]
  · cases second with
    | leaf _ => simp [prNodeBits, prExpectedBits]
    | node left right => cases right <;> simp [prNodeBits, prExpectedBits]
  · cases first with
    | node _ _ => simp [prNodeBits, prExpectedBits, Term.ofTree]
    | leaf tag =>
        cases tag with
        | zero => cases second <;>
            simp [prNodeBits, prExpectedBits, Term.ofTree]
        | succ tag =>
            cases tag with
            | zero =>
                cases body : Term.ofTree second <;>
                  simp [prNodeBits, prExpectedBits, Term.ofTree, body]
            | succ tag =>
                cases tag with
                | zero =>
                    cases second with
                    | leaf _ => simp [prNodeBits, prExpectedBits, Term.ofTree]
                    | node left right =>
                        cases leftTerm : Term.ofTree left <;>
                          cases rightTerm : Term.ofTree right <;>
                            simp [prNodeBits, prExpectedBits, Term.ofTree,
                              leftTerm, rightTerm]
                | succ tag =>
                    cases tag with
                    | zero =>
                        cases second with
                        | leaf _ => simp [prNodeBits, prExpectedBits, Term.ofTree]
                        | node left right =>
                            cases leftTerm : Term.ofTree left <;>
                              cases rightTerm : Term.ofTree right <;>
                                simp [prNodeBits, prExpectedBits, Term.ofTree,
                                  leftTerm, rightTerm]
                    | succ tag =>
                        cases tag with
                        | zero =>
                            cases second with
                            | leaf _ => simp [prNodeBits, prExpectedBits, Term.ofTree]
                            | node left right =>
                                cases code : PRCode.ofTree left <;>
                                  cases args : TermArgs.ofTree right <;>
                                    simp [prNodeBits, prExpectedBits, Term.ofTree,
                                      code, args]
                        | succ tag => simp [prNodeBits, prExpectedBits, Term.ofTree]
  · cases term : Term.ofTree first <;>
      cases args : TermArgs.ofTree second <;>
        simp [prNodeBits, prExpectedBits, TermArgs.ofTree, term, args]
  · cases first with
    | node _ _ => simp [prNodeBits, prExpectedBits, Formula.ofTree]
    | leaf tag =>
        cases tag with
        | zero =>
            cases second with
            | leaf _ => simp [prNodeBits, prExpectedBits, Formula.ofTree]
            | node left right =>
                cases leftTerm : Term.ofTree left <;>
                  cases rightTerm : Term.ofTree right <;>
                    simp [prNodeBits, prExpectedBits, Formula.ofTree,
                      leftTerm, rightTerm]
        | succ tag =>
            cases tag with
            | zero =>
                cases second with
                | leaf _ => simp [prNodeBits, prExpectedBits, Formula.ofTree]
                | node left right =>
                    cases leftFormula : Formula.ofTree left <;>
                      cases rightFormula : Formula.ofTree right <;>
                        simp [prNodeBits, prExpectedBits, Formula.ofTree,
                          leftFormula, rightFormula]
            | succ tag =>
                cases tag with
                | zero =>
                    cases body : Formula.ofTree second <;>
                      simp [prNodeBits, prExpectedBits, Formula.ofTree, body]
                | succ tag => simp [prNodeBits, prExpectedBits, Formula.ofTree]
  · simp [prNodeBits, prExpectedBits]
  · simp [prNodeBits, prExpectedBits]
  · simp [prNodeBits, prExpectedBits]
  · rfl

private theorem prTreeBits_correct (tree : Tree) :
    prTreeBits tree = prExpectedBits tree := by
  induction tree with
  | leaf value => exact prLeafBits_expected value
  | node first second firstHypothesis secondHypothesis =>
      simpa only [prTreeBits, firstHypothesis, secondHypothesis] using
        prNodeBits_expected first second

private theorem prFoldTree_correct (tree : Tree) :
    cantorTreeFold prFoldLeaf prFoldNode tree =
      prBitsCode (prExpectedBits tree) := by
  rw [prFoldTree_sound, prTreeBits_correct]

def cantorPRCodeValid (number : Nat) : Bool :=
  prBitsOfCode (cantorFoldNumeric prFoldLeaf prFoldNode number) 5

def cantorPRArgsValid (number : Nat) : Bool :=
  prBitsOfCode (cantorFoldNumeric prFoldLeaf prFoldNode number) 6

def cantorTermValid (number : Nat) : Bool :=
  prBitsOfCode (cantorFoldNumeric prFoldLeaf prFoldNode number) 12

def cantorTermArgsValid (number : Nat) : Bool :=
  prBitsOfCode (cantorFoldNumeric prFoldLeaf prFoldNode number) 13

def cantorFormulaValid (number : Nat) : Bool :=
  prBitsOfCode (cantorFoldNumeric prFoldLeaf prFoldNode number) 14

theorem cantorPRCodeValid_correct (number : Nat) :
    cantorPRCodeValid number = (PRCode.ofTree (cantorTreeOf number)).isSome := by
  simp [cantorPRCodeValid, cantorFoldNumeric_correct, prFoldTree_correct,
    prBitsOfCode_code, prExpectedBits]

theorem cantorPRArgsValid_correct (number : Nat) :
    cantorPRArgsValid number = (PRArgs.ofTree (cantorTreeOf number)).isSome := by
  simp [cantorPRArgsValid, cantorFoldNumeric_correct, prFoldTree_correct,
    prBitsOfCode_code, prExpectedBits]

theorem cantorTermValid_correct (number : Nat) :
    cantorTermValid number = (Term.ofTree (cantorTreeOf number)).isSome := by
  simp [cantorTermValid, cantorFoldNumeric_correct, prFoldTree_correct,
    prBitsOfCode_code, prExpectedBits]

theorem cantorTermArgsValid_correct (number : Nat) :
    cantorTermArgsValid number = (TermArgs.ofTree (cantorTreeOf number)).isSome := by
  simp [cantorTermArgsValid, cantorFoldNumeric_correct, prFoldTree_correct,
    prBitsOfCode_code, prExpectedBits]

theorem cantorFormulaValid_correct (number : Nat) :
    cantorFormulaValid number = (Formula.ofTree (cantorTreeOf number)).isSome := by
  simp [cantorFormulaValid, cantorFoldNumeric_correct, prFoldTree_correct,
    prBitsOfCode_code, prExpectedBits]

theorem cantorPRCodeValid_primrec : Primrec cantorPRCodeValid := by
  have folded : Primrec (cantorFoldNumeric prFoldLeaf prFoldNode) :=
    cantorFoldNumeric_primrec _ _ prFoldLeaf_primrec prFoldNode_primrec
  have bit : Primrec (fun bits : PRValidityBits => bits 5) := Primrec.dom_finite _
  exact (bit.comp (prBitsOfCode_primrec.comp folded)).of_eq (fun _ => rfl)

theorem cantorPRArgsValid_primrec : Primrec cantorPRArgsValid := by
  have folded : Primrec (cantorFoldNumeric prFoldLeaf prFoldNode) :=
    cantorFoldNumeric_primrec _ _ prFoldLeaf_primrec prFoldNode_primrec
  have bit : Primrec (fun bits : PRValidityBits => bits 6) := Primrec.dom_finite _
  exact (bit.comp (prBitsOfCode_primrec.comp folded)).of_eq (fun _ => rfl)

theorem cantorTermValid_primrec : Primrec cantorTermValid := by
  have folded : Primrec (cantorFoldNumeric prFoldLeaf prFoldNode) :=
    cantorFoldNumeric_primrec _ _ prFoldLeaf_primrec prFoldNode_primrec
  have bit : Primrec (fun bits : PRValidityBits => bits 12) := Primrec.dom_finite _
  exact (bit.comp (prBitsOfCode_primrec.comp folded)).of_eq (fun _ => rfl)

theorem cantorTermArgsValid_primrec : Primrec cantorTermArgsValid := by
  have folded : Primrec (cantorFoldNumeric prFoldLeaf prFoldNode) :=
    cantorFoldNumeric_primrec _ _ prFoldLeaf_primrec prFoldNode_primrec
  have bit : Primrec (fun bits : PRValidityBits => bits 13) := Primrec.dom_finite _
  exact (bit.comp (prBitsOfCode_primrec.comp folded)).of_eq (fun _ => rfl)

theorem cantorFormulaValid_primrec : Primrec cantorFormulaValid := by
  have folded : Primrec (cantorFoldNumeric prFoldLeaf prFoldNode) :=
    cantorFoldNumeric_primrec _ _ prFoldLeaf_primrec prFoldNode_primrec
  have bit : Primrec (fun bits : PRValidityBits => bits 14) := Primrec.dom_finite _
  exact (bit.comp (prBitsOfCode_primrec.comp folded)).of_eq (fun _ => rfl)

theorem cantorPRCodeWellFormed_primrec :
    PrimrecPred (fun number : Nat =>
      (PRCode.ofTree (cantorTreeOf number)).isSome = true) := by
  have flag : PrimrecPred (fun number : Nat => cantorPRCodeValid number = true) :=
    Primrec.eq.comp cantorPRCodeValid_primrec (Primrec.const true)
  exact flag.of_eq (fun number => by simp [cantorPRCodeValid_correct])

theorem cantorPRArgsWellFormed_primrec :
    PrimrecPred (fun number : Nat =>
      (PRArgs.ofTree (cantorTreeOf number)).isSome = true) := by
  have flag : PrimrecPred (fun number : Nat => cantorPRArgsValid number = true) :=
    Primrec.eq.comp cantorPRArgsValid_primrec (Primrec.const true)
  exact flag.of_eq (fun number => by simp [cantorPRArgsValid_correct])

theorem cantorTermWellFormed_primrec :
    PrimrecPred (fun number : Nat =>
      (Term.ofTree (cantorTreeOf number)).isSome = true) := by
  have flag : PrimrecPred (fun number : Nat => cantorTermValid number = true) :=
    Primrec.eq.comp cantorTermValid_primrec (Primrec.const true)
  exact flag.of_eq (fun number => by simp [cantorTermValid_correct])

theorem cantorTermArgsWellFormed_primrec :
    PrimrecPred (fun number : Nat =>
      (TermArgs.ofTree (cantorTreeOf number)).isSome = true) := by
  have flag : PrimrecPred (fun number : Nat => cantorTermArgsValid number = true) :=
    Primrec.eq.comp cantorTermArgsValid_primrec (Primrec.const true)
  exact flag.of_eq (fun number => by simp [cantorTermArgsValid_correct])

theorem cantorFormulaWellFormed_primrec :
    PrimrecPred (fun number : Nat =>
      (Formula.ofTree (cantorTreeOf number)).isSome = true) := by
  have flag : PrimrecPred (fun number : Nat => cantorFormulaValid number = true) :=
    Primrec.eq.comp cantorFormulaValid_primrec (Primrec.const true)
  exact flag.of_eq (fun number => by simp [cantorFormulaValid_correct])

def cantorTaggedBody (tag number : Nat) : Option Nat :=
  if number % 2 = 1 ∧ cantorLeft (number / 2) = 2 * tag then
    some (cantorRight (number / 2))
  else none

theorem cantorTaggedBody_primrec : Primrec₂ cantorTaggedBody := by
  have half : Primrec (fun input : Nat × Nat => input.2 / 2) :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have parity : PrimrecPred (fun input : Nat × Nat => input.2 % 2 = 1) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 1)
  have leftCode : Primrec (fun input : Nat × Nat =>
      cantorLeft (input.2 / 2)) := cantorLeft_primrec.comp half
  have doubled : Primrec (fun input : Nat × Nat => 2 * input.1) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst
  have tagMatch : PrimrecPred (fun input : Nat × Nat =>
      cantorLeft (input.2 / 2) = 2 * input.1) :=
    Primrec.eq.comp leftCode doubled
  have rightCode : Primrec (fun input : Nat × Nat =>
      cantorRight (input.2 / 2)) := cantorRight_primrec.comp half
  exact (Primrec.ite (parity.and tagMatch)
    (Primrec.option_some.comp rightCode) (Primrec.const none)).to₂.of_eq
      (fun _ _ => rfl)

theorem cantorTaggedBody_correct (tag : Nat) (tree : Tree) :
    (cantorTaggedBody tag (cantorTreeCode tree)).map cantorTreeOf =
      match tree with
      | .node (.leaf foundTag) body =>
          if foundTag = tag then some body else none
      | _ => none := by
  cases tree with
  | leaf value => simp [cantorTaggedBody, cantorTreeCode]
  | node first second =>
      have parity : cantorTreeCode (.node first second) % 2 = 1 := by
        simp [cantorTreeCode]
      have half : cantorTreeCode (.node first second) / 2 =
          cantorPair (cantorTreeCode first) (cantorTreeCode second) := by
        simp [cantorTreeCode]
        omega
      simp only [cantorTaggedBody, parity, half, cantorLeft_pair,
        cantorRight_pair, true_and]
      cases first with
      | leaf value =>
          by_cases same : value = tag
          · subst value
            simp [cantorTreeCode, cantorTreeOf_code]
          · simp [cantorTreeCode, same,
              show 2 * value ≠ 2 * tag by omega]
      | node innerFirst innerSecond =>
          have different : cantorTreeCode (.node innerFirst innerSecond) ≠
              2 * tag := by
            simp [cantorTreeCode]
            omega
          simp [different]

def cantorTaggedFormulaValid (tag number : Nat) : Bool :=
  ((cantorTaggedBody tag number).map cantorFormulaValid).getD false

theorem cantorTaggedFormulaValid_primrec :
    Primrec₂ cantorTaggedFormulaValid := by
  have mapped : Primrec (fun input : Option Nat =>
      input.map cantorFormulaValid) :=
    Primrec.option_map₁ cantorFormulaValid_primrec
  exact (Primrec.option_getD_default.comp
    (mapped.comp cantorTaggedBody_primrec)).to₂.of_eq
      (fun _ _ => rfl)

theorem cantorTaggedFormulaValid_correct (tag : Nat) (tree : Tree) :
    cantorTaggedFormulaValid tag (cantorTreeCode tree) =
      match tree with
      | .node (.leaf foundTag) body =>
          if foundTag = tag then (Formula.ofTree body).isSome else false
      | _ => false := by
  have rewrites (code : Nat) :
      cantorFormulaValid code =
        (Formula.ofTree (cantorTreeOf code)).isSome :=
    cantorFormulaValid_correct code
  simp only [cantorTaggedFormulaValid]
  have functionEq : cantorFormulaValid =
      (fun code : Nat => (Formula.ofTree (cantorTreeOf code)).isSome) :=
    funext rewrites
  rw [functionEq]
  have mapTree :
      ((cantorTaggedBody tag (cantorTreeCode tree)).map
        (fun code => (Formula.ofTree (cantorTreeOf code)).isSome)).getD false =
      (((cantorTaggedBody tag (cantorTreeCode tree)).map cantorTreeOf).map
        (fun subtree => (Formula.ofTree subtree).isSome)).getD false := by
    cases cantorTaggedBody tag (cantorTreeCode tree) <;> rfl
  rw [mapTree, cantorTaggedBody_correct]
  cases tree with
  | leaf _ => rfl
  | node first second =>
      cases first with
      | leaf foundTag => by_cases same : foundTag = tag <;> simp [same]
      | node _ _ => rfl

def cantorLeafShape (number : Nat) : Bool := decide (number % 2 = 0)

theorem cantorLeafShape_primrec : Primrec cantorLeafShape := by
  have even : PrimrecPred (fun number : Nat => number % 2 = 0) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)
  exact even.decide.of_eq (fun _ => rfl)

theorem cantorLeafShape_correct (tree : Tree) :
    cantorLeafShape (cantorTreeCode tree) =
      match tree with | .leaf _ => true | _ => false := by
  cases tree with
  | leaf _ => simp [cantorLeafShape, cantorTreeCode]
  | node _ _ => simp [cantorLeafShape, cantorTreeCode]

def cantorNodeShape (firstValid secondValid : Nat → Bool)
    (number : Nat) : Bool :=
  if number % 2 = 1 then
    firstValid (cantorLeft (number / 2)) &&
      secondValid (cantorRight (number / 2))
  else false

theorem cantorNodeShape_primrec
    (firstValid secondValid : Nat → Bool)
    (firstPrimitive : Primrec firstValid)
    (secondPrimitive : Primrec secondValid) :
    Primrec (cantorNodeShape firstValid secondValid) := by
  have half : Primrec (fun number : Nat => number / 2) :=
    Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  have odd : PrimrecPred (fun number : Nat => number % 2 = 1) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 1)
  have firstCode : Primrec (fun number : Nat =>
      firstValid (cantorLeft (number / 2))) :=
    firstPrimitive.comp (cantorLeft_primrec.comp half)
  have secondCode : Primrec (fun number : Nat =>
      secondValid (cantorRight (number / 2))) :=
    secondPrimitive.comp (cantorRight_primrec.comp half)
  have both : Primrec (fun number : Nat =>
      firstValid (cantorLeft (number / 2)) &&
        secondValid (cantorRight (number / 2))) :=
    (show Primrec₂ (fun first second : Bool => first && second) from
      Primrec.dom_finite _).comp firstCode secondCode
  exact (Primrec.ite odd both (Primrec.const false)).of_eq (fun _ => rfl)

theorem cantorNodeShape_correct
    (firstValid secondValid : Nat → Bool) (tree : Tree) :
    cantorNodeShape firstValid secondValid (cantorTreeCode tree) =
      match tree with
      | .leaf _ => false
      | .node first second =>
          firstValid (cantorTreeCode first) && secondValid (cantorTreeCode second) := by
  cases tree with
  | leaf _ => simp [cantorNodeShape, cantorTreeCode]
  | node first second =>
      have parity : cantorTreeCode (.node first second) % 2 = 1 := by
        simp [cantorTreeCode]
      have half : cantorTreeCode (.node first second) / 2 =
          cantorPair (cantorTreeCode first) (cantorTreeCode second) := by
        simp [cantorTreeCode]
        omega
      simp [cantorNodeShape, parity, half, cantorLeft_pair, cantorRight_pair]

def cantorTaggedValid (bodyValid : Nat → Bool) (tag number : Nat) : Bool :=
  ((cantorTaggedBody tag number).map bodyValid).getD false

theorem cantorTaggedValid_primrec
    (bodyValid : Nat → Bool) (bodyPrimitive : Primrec bodyValid) :
    Primrec₂ (cantorTaggedValid bodyValid) := by
  have mapped : Primrec (fun input : Option Nat => input.map bodyValid) :=
    Primrec.option_map₁ bodyPrimitive
  exact (Primrec.option_getD_default.comp
    (mapped.comp cantorTaggedBody_primrec)).to₂.of_eq (fun _ _ => rfl)

theorem cantorTaggedValid_correct
    (bodyValid : Nat → Bool) (validTree : Tree → Bool)
    (bodyCorrect : ∀ tree, bodyValid (cantorTreeCode tree) = validTree tree)
    (tag : Nat) (tree : Tree) :
    cantorTaggedValid bodyValid tag (cantorTreeCode tree) =
      match tree with
      | .node (.leaf foundTag) body =>
          if foundTag = tag then validTree body else false
      | _ => false := by
  have rewrites (code : Nat) :
      bodyValid code = validTree (cantorTreeOf code) := by
    calc
      bodyValid code = bodyValid (cantorTreeCode (cantorTreeOf code)) := by
        rw [cantorTreeCode_of]
      _ = validTree (cantorTreeOf code) := bodyCorrect _
  simp only [cantorTaggedValid]
  have functionEq : bodyValid = fun code : Nat => validTree (cantorTreeOf code) :=
    funext rewrites
  rw [functionEq]
  have mapTree :
      ((cantorTaggedBody tag (cantorTreeCode tree)).map
        (fun code => validTree (cantorTreeOf code))).getD false =
      (((cantorTaggedBody tag (cantorTreeCode tree)).map cantorTreeOf).map
        validTree).getD false := by
    cases cantorTaggedBody tag (cantorTreeCode tree) <;> rfl
  rw [mapTree, cantorTaggedBody_correct]
  cases tree with
  | leaf _ => rfl
  | node first second =>
      cases first with
      | leaf foundTag => by_cases same : foundTag = tag <;> simp [same]
      | node _ _ => rfl

def cantorWeakenAxiomValid (number : Nat) : Bool :=
  cantorTaggedValid (cantorNodeShape cantorFormulaValid cantorFormulaValid) 0 number

theorem cantorWeakenAxiomValid_primrec : Primrec cantorWeakenAxiomValid := by
  have body : Primrec (cantorNodeShape cantorFormulaValid cantorFormulaValid) :=
    cantorNodeShape_primrec _ _ cantorFormulaValid_primrec cantorFormulaValid_primrec
  exact ((cantorTaggedValid_primrec _ body).comp (Primrec.const 0) Primrec.id).of_eq
    (fun _ => rfl)

theorem cantorWeakenAxiomValid_correct (tree : Tree) :
    cantorWeakenAxiomValid (cantorTreeCode tree) =
      match tree with
      | .node (.leaf 0) (.node first second) =>
          (Formula.ofTree first).isSome && (Formula.ofTree second).isSome
      | _ => false := by
  have bodyCorrect (body : Tree) :
      cantorNodeShape cantorFormulaValid cantorFormulaValid (cantorTreeCode body) =
        match body with
        | .leaf _ => false
        | .node first second =>
            (Formula.ofTree first).isSome && (Formula.ofTree second).isSome := by
    rw [cantorNodeShape_correct]
    cases body with
    | leaf _ => rfl
    | node first second =>
        simp only [cantorFormulaValid_correct, cantorTreeOf_code]
  rw [cantorWeakenAxiomValid,
    cantorTaggedValid_correct _ _ bodyCorrect 0 tree]
  cases tree with
  | leaf _ => rfl
  | node first second =>
      cases first with
      | leaf foundTag =>
          by_cases same : foundTag = 0
          · subst foundTag
            cases second <;> rfl
          · simp [same]
      | node _ _ => rfl

theorem cantorWeakenAxiomValid_tag (body : Tree) :
    cantorWeakenAxiomValid (cantorTreeCode (.node (.leaf 0) body)) =
      (AxiomCode.ofTree (.node (.leaf 0) body)).isSome := by
  cases body with
  | leaf _ => simp [cantorWeakenAxiomValid_correct, AxiomCode.ofTree]
  | node first second =>
      simp only [cantorWeakenAxiomValid_correct, AxiomCode.ofTree]
      cases Formula.ofTree first <;> cases Formula.ofTree second <;> rfl

def cantorUniversalEliminateAxiomValid (number : Nat) : Bool :=
  cantorTaggedValid (cantorNodeShape cantorFormulaValid cantorTermValid) 5 number

theorem cantorUniversalEliminateAxiomValid_primrec :
    Primrec cantorUniversalEliminateAxiomValid := by
  have body : Primrec (cantorNodeShape cantorFormulaValid cantorTermValid) :=
    cantorNodeShape_primrec _ _ cantorFormulaValid_primrec cantorTermValid_primrec
  exact ((cantorTaggedValid_primrec _ body).comp (Primrec.const 5) Primrec.id).of_eq
    (fun _ => rfl)

theorem cantorUniversalEliminateAxiomValid_correct (tree : Tree) :
    cantorUniversalEliminateAxiomValid (cantorTreeCode tree) =
      match tree with
      | .node (.leaf 5) (.node body term) =>
          (Formula.ofTree body).isSome && (Term.ofTree term).isSome
      | _ => false := by
  have bodyCorrect (body : Tree) :
      cantorNodeShape cantorFormulaValid cantorTermValid (cantorTreeCode body) =
        match body with
        | .leaf _ => false
        | .node formula term =>
            (Formula.ofTree formula).isSome && (Term.ofTree term).isSome := by
    rw [cantorNodeShape_correct]
    cases body with
    | leaf _ => rfl
    | node first second =>
        simp only [cantorFormulaValid_correct, cantorTermValid_correct,
          cantorTreeOf_code]
  rw [cantorUniversalEliminateAxiomValid,
    cantorTaggedValid_correct _ _ bodyCorrect 5 tree]
  cases tree with
  | leaf _ => rfl
  | node first second =>
      cases first with
      | leaf foundTag =>
          by_cases same : foundTag = 5
          · subst foundTag
            cases second <;> rfl
          · simp [same]
      | node _ _ => rfl

theorem cantorUniversalEliminateAxiomValid_tag (body : Tree) :
    cantorUniversalEliminateAxiomValid (cantorTreeCode (.node (.leaf 5) body)) =
      (AxiomCode.ofTree (.node (.leaf 5) body)).isSome := by
  cases body with
  | leaf _ => simp [cantorUniversalEliminateAxiomValid_correct, AxiomCode.ofTree]
  | node first second =>
      simp only [cantorUniversalEliminateAxiomValid_correct, AxiomCode.ofTree]
      cases Formula.ofTree first <;> cases Term.ofTree second <;> rfl

#guard cantorUniversalEliminateAxiomValid
    (cantorTreeCode ((.universalEliminate .bottom .zero : AxiomCode).toTree)) == true
#guard cantorUniversalEliminateAxiomValid
    (cantorTreeCode (.node (.leaf 5) (.node (.leaf 0) (.leaf 1)))) == false

#guard cantorWeakenAxiomValid 5 == true
#guard cantorWeakenAxiomValid 71 == false

#guard cantorPRCodeValid 0 == true
#guard cantorPRCodeValid 1 == true
#guard cantorPRCodeValid 2 == false
#guard cantorPRCodeValid 3 == false
#guard cantorPRArgsValid 1 == true
#guard cantorPRArgsValid 2 == false
#guard cantorPRArgsValid 3 == true
#guard cantorTermValid 0 == true
#guard cantorTermValid 1 == true
#guard cantorTermValid 2 == false
#guard cantorTermArgsValid 3 == true
#guard cantorFormulaValid 0 == true
#guard cantorFormulaValid 1 == false
#guard cantorFormulaValid 21 == true
#guard cantorFormulaValid 47 == false
#guard cantorTaggedBody 2 47 == some 2
#guard cantorTaggedBody 3 47 == none
#guard cantorTaggedFormulaValid 2 47 == false
#guard cantorTaggedFormulaValid 2 21 == true

#print axioms cantorPRCodeValid_correct
#print axioms cantorPRCodeValid_primrec
#print axioms cantorPRArgsValid_correct
#print axioms cantorPRArgsValid_primrec
#print axioms cantorTermValid_correct
#print axioms cantorTermValid_primrec
#print axioms cantorTermArgsValid_correct
#print axioms cantorTermArgsValid_primrec
#print axioms cantorFormulaValid_correct
#print axioms cantorFormulaValid_primrec
#print axioms cantorPRCodeWellFormed_primrec
#print axioms cantorPRArgsWellFormed_primrec
#print axioms cantorTermWellFormed_primrec
#print axioms cantorTermArgsWellFormed_primrec
#print axioms cantorFormulaWellFormed_primrec
#print axioms cantorTaggedBody_correct
#print axioms cantorTaggedBody_primrec
#print axioms cantorTaggedFormulaValid_correct
#print axioms cantorTaggedFormulaValid_primrec
#print axioms cantorLeafShape_correct
#print axioms cantorLeafShape_primrec
#print axioms cantorNodeShape_correct
#print axioms cantorNodeShape_primrec
#print axioms cantorTaggedValid_correct
#print axioms cantorTaggedValid_primrec
#print axioms cantorWeakenAxiomValid_correct
#print axioms cantorWeakenAxiomValid_primrec
#print axioms cantorWeakenAxiomValid_tag
#print axioms cantorUniversalEliminateAxiomValid_correct
#print axioms cantorUniversalEliminateAxiomValid_primrec
#print axioms cantorUniversalEliminateAxiomValid_tag

end Kafes.Aritmetik
