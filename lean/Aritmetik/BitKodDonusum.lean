import Aritmetik.KodDonusum
import Aritmetik.KompaktKod

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

def bitFoldValue (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (table : List Nat) (number : Nat) : Nat :=
  if number % 2 = 0 then leaf (number / 2)
  else node (table[Kafes.Sayi.left (number / 2)]?.getD 0)
    (table[Kafes.Sayi.right (number / 2)]?.getD 0)

def bitFoldTable (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (limit : Nat) : List Nat :=
  limit.rec [] (fun number table =>
    table ++ [bitFoldValue leaf node table number])

def bitFoldNumeric (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (number : Nat) : Nat :=
  (bitFoldTable leaf node (number + 1))[number]?.getD 0

theorem bitFoldTable_succ (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (number : Nat) :
    bitFoldTable leaf node (number + 1) =
      bitFoldTable leaf node number ++
        [bitFoldValue leaf node (bitFoldTable leaf node number) number] := rfl

theorem bitFoldTable_length (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (limit : Nat) : (bitFoldTable leaf node limit).length = limit := by
  induction limit with
  | zero => rfl
  | succ limit hypothesis =>
      rw [bitFoldTable_succ, List.length_append,
        List.length_singleton, hypothesis]

theorem bitFoldValue_sound (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (table : List Nat) (number : Nat)
    (previous : ∀ index, index < number →
      table[index]?.getD 0 =
        cantorTreeFold leaf node (Kafes.Sayi.treeOf index)) :
    bitFoldValue leaf node table number =
      cantorTreeFold leaf node (Kafes.Sayi.treeOf number) := by
  by_cases even : number % 2 = 0
  · rw [bitFoldValue, Kafes.Sayi.treeOf]
    simp [even, cantorTreeFold]
  · have half : number / 2 < number := by omega
    have leftBound : Kafes.Sayi.left (number / 2) < number :=
      lt_of_le_of_lt (Kafes.Sayi.left_le _) half
    have rightBound : Kafes.Sayi.right (number / 2) < number :=
      lt_of_le_of_lt (Kafes.Sayi.right_le _) half
    rw [bitFoldValue, Kafes.Sayi.treeOf]
    simp only [even, ite_false, cantorTreeFold,
      previous _ leftBound, previous _ rightBound]

theorem bitFoldTable_sound (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (limit : Nat) :
    ∀ index, index < limit →
      (bitFoldTable leaf node limit)[index]?.getD 0 =
        cantorTreeFold leaf node (Kafes.Sayi.treeOf index) := by
  induction limit with
  | zero =>
      intro index smaller
      omega
  | succ limit hypothesis =>
      intro index smaller
      by_cases old : index < limit
      · rw [bitFoldTable_succ,
          List.getElem?_append_left
            (by rw [bitFoldTable_length]; exact old)]
        exact hypothesis index old
      · have same : index = limit := by omega
        subst index
        have hit :
            (bitFoldTable leaf node (limit + 1))[limit]? =
              some (bitFoldValue leaf node
                (bitFoldTable leaf node limit) limit) := by
          simpa only [bitFoldTable_succ, bitFoldTable_length] using
            (List.getElem?_concat_length
              (l := bitFoldTable leaf node limit)
              (a := bitFoldValue leaf node
                (bitFoldTable leaf node limit) limit))
        rw [hit]
        simpa only [Option.getD_some] using
          bitFoldValue_sound leaf node (bitFoldTable leaf node limit)
            limit hypothesis

theorem bitFoldNumeric_correct (leaf : Nat → Nat)
    (node : Nat → Nat → Nat) (number : Nat) :
    bitFoldNumeric leaf node number =
      cantorTreeFold leaf node (Kafes.Sayi.treeOf number) :=
  bitFoldTable_sound leaf node (number + 1) number (by omega)

theorem bitFoldValue_primrec (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (leafPrimitive : Primrec leaf) (nodePrimitive : Primrec₂ node) :
    Primrec₂ (fun (number : Nat) (table : List Nat) =>
      bitFoldValue leaf node table number) := by
  have half : Primrec (fun input : Nat × List Nat => input.1 / 2) :=
    Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
  have parity : PrimrecPred (fun input : Nat × List Nat =>
      input.1 % 2 = 0) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.const 0)
  have leftIndex : Primrec (fun input : Nat × List Nat =>
      Kafes.Sayi.left (input.1 / 2)) := sayi_left_primrec.comp half
  have rightIndex : Primrec (fun input : Nat × List Nat =>
      Kafes.Sayi.right (input.1 / 2)) := sayi_right_primrec.comp half
  have leftValue : Primrec (fun input : Nat × List Nat =>
      input.2[Kafes.Sayi.left (input.1 / 2)]?.getD 0) :=
    Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp Primrec.snd leftIndex)
  have rightValue : Primrec (fun input : Nat × List Nat =>
      input.2[Kafes.Sayi.right (input.1 / 2)]?.getD 0) :=
    Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp Primrec.snd rightIndex)
  have branch : Primrec (fun input : Nat × List Nat =>
      bitFoldValue leaf node input.2 input.1) :=
    (Primrec.ite parity (leafPrimitive.comp half)
      (nodePrimitive.comp leftValue rightValue)).of_eq
        (fun _ => rfl)
  exact branch.to₂

theorem bitFoldTable_primrec (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (leafPrimitive : Primrec leaf) (nodePrimitive : Primrec₂ node) :
    Primrec (bitFoldTable leaf node) := by
  have value : Primrec₂ (fun (number : Nat) (table : List Nat) =>
      bitFoldValue leaf node table number) :=
    bitFoldValue_primrec leaf node leafPrimitive nodePrimitive
  have step : Primrec₂ (fun (number : Nat) (table : List Nat) =>
      table ++ [bitFoldValue leaf node table number]) :=
    Primrec.list_concat.comp₂ Primrec₂.right value
  exact (Primrec.nat_rec₁ ([] : List Nat) step).of_eq (fun _ => rfl)

theorem bitFoldNumeric_primrec (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (leafPrimitive : Primrec leaf) (nodePrimitive : Primrec₂ node) :
    Primrec (bitFoldNumeric leaf node) := by
  have table : Primrec (fun number : Nat =>
      bitFoldTable leaf node (number + 1)) :=
    (bitFoldTable_primrec leaf node leafPrimitive nodePrimitive).comp
      (Primrec.succ.comp Primrec.id)
  exact (Primrec.option_getD_default.comp
    (Primrec.list_getElem?.comp table Primrec.id)).of_eq (fun _ => rfl)

def bitToCantorCode (number : Nat) : Nat :=
  bitFoldNumeric bitLeafCode cantorTermNodeCode number

#guard (List.range 32).all (fun number =>
  cantorToBitCode (bitToCantorCode number) == number)

theorem bitToCantorCode_correct (number : Nat) :
    bitToCantorCode number =
      cantorTreeCode (Kafes.Sayi.treeOf number) := by
  rw [bitToCantorCode, bitFoldNumeric_correct]
  induction Kafes.Sayi.treeOf number with
  | leaf value => rfl
  | node first second firstHypothesis secondHypothesis =>
      simp [cantorTreeFold, cantorTermNodeCode, cantorTreeCode,
        firstHypothesis, secondHypothesis]

theorem bitToCantorCode_primrec : Primrec bitToCantorCode :=
  bitFoldNumeric_primrec bitLeafCode cantorTermNodeCode
    bitLeafCode_primrec cantorTermNodeCode_primrec

theorem bitToCantorCode_of_tree (tree : Tree) :
    bitToCantorCode tree.code = cantorTreeCode tree := by
  rw [bitToCantorCode_correct, Kafes.Sayi.treeOf_code]

theorem bitToCantorCode_of_formula (formula : Formula) :
    bitToCantorCode formula.code = formula.cantorCode :=
  bitToCantorCode_of_tree (Kafes.Sayi.Coded.toTree formula)

theorem bitToCantorCode_of_proof (proof : Proof) :
    bitToCantorCode proof.code = proof.cantorCode :=
  bitToCantorCode_of_tree (Kafes.Sayi.Coded.toTree proof)

theorem bitToCantorCode_left_inverse (number : Nat) :
    bitToCantorCode (cantorToBitCode number) = number := by
  rw [cantorToBitCode_correct, bitToCantorCode_correct,
    Kafes.Sayi.treeOf_code, cantorTreeCode_of]

theorem bitToCantorCode_right_inverse (number : Nat) :
    cantorToBitCode (bitToCantorCode number) = number := by
  rw [bitToCantorCode_correct, cantorToBitCode_correct,
    cantorTreeOf_code, tree_code_of]

#print axioms bitToCantorCode_primrec
#print axioms bitToCantorCode_left_inverse
#print axioms bitToCantorCode_right_inverse

end Kafes.Aritmetik
