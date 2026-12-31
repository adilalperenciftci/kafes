import Aritmetik.CantorKod

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

def cantorTreeFold (leaf : Nat → Nat) (node : Nat → Nat → Nat) : Tree → Nat
  | .leaf value => leaf value
  | .node first second =>
      node (cantorTreeFold leaf node first) (cantorTreeFold leaf node second)

def cantorFoldValue (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (table : List Nat) (number : Nat) : Nat :=
  if number % 2 = 0 then leaf (number / 2)
  else node (table[cantorLeft (number / 2)]?.getD 0)
    (table[cantorRight (number / 2)]?.getD 0)

def cantorFoldTable (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (limit : Nat) : List Nat :=
  limit.rec [] (fun number table =>
    table ++ [cantorFoldValue leaf node table number])

def cantorFoldNumeric (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (number : Nat) : Nat :=
  (cantorFoldTable leaf node (number + 1))[number]?.getD 0

theorem cantorFoldTable_zero (leaf : Nat → Nat) (node : Nat → Nat → Nat) :
    cantorFoldTable leaf node 0 = [] := rfl

theorem cantorFoldTable_succ (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (number : Nat) :
    cantorFoldTable leaf node (number + 1) =
      cantorFoldTable leaf node number ++
        [cantorFoldValue leaf node (cantorFoldTable leaf node number) number] := rfl

theorem cantorFoldTable_length (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (limit : Nat) : (cantorFoldTable leaf node limit).length = limit := by
  induction limit with
  | zero => rfl
  | succ limit hypothesis =>
      rw [cantorFoldTable_succ, List.length_append,
        List.length_singleton, hypothesis]

theorem cantorFoldValue_sound (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (table : List Nat) (number : Nat)
    (previous : ∀ index, index < number →
      table[index]?.getD 0 = cantorTreeFold leaf node (cantorTreeOf index)) :
    cantorFoldValue leaf node table number =
      cantorTreeFold leaf node (cantorTreeOf number) := by
  by_cases even : number % 2 = 0
  · rw [cantorFoldValue, cantorTreeOf]
    simp [even, cantorTreeFold]
  · have half : number / 2 < number := by omega
    have leftBound : cantorLeft (number / 2) < number :=
      lt_of_le_of_lt (cantorLeft_le _) half
    have rightBound : cantorRight (number / 2) < number :=
      lt_of_le_of_lt (cantorRight_le _) half
    rw [cantorFoldValue, cantorTreeOf]
    simp only [even, ite_false, cantorTreeFold,
      previous _ leftBound, previous _ rightBound]

theorem cantorFoldTable_sound (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (limit : Nat) :
    ∀ index, index < limit →
      (cantorFoldTable leaf node limit)[index]?.getD 0 =
        cantorTreeFold leaf node (cantorTreeOf index) := by
  induction limit with
  | zero =>
      intro index smaller
      omega
  | succ limit hypothesis =>
      intro index smaller
      by_cases old : index < limit
      · rw [cantorFoldTable_succ,
          List.getElem?_append_left
            (by rw [cantorFoldTable_length]; exact old)]
        exact hypothesis index old
      · have same : index = limit := by omega
        subst index
        have hit :
            (cantorFoldTable leaf node (limit + 1))[limit]? =
              some (cantorFoldValue leaf node
                (cantorFoldTable leaf node limit) limit) := by
          simpa only [cantorFoldTable_succ, cantorFoldTable_length] using
            (List.getElem?_concat_length
              (l := cantorFoldTable leaf node limit)
              (a := cantorFoldValue leaf node
                (cantorFoldTable leaf node limit) limit))
        rw [hit]
        simpa only [Option.getD_some] using
          cantorFoldValue_sound leaf node (cantorFoldTable leaf node limit)
            limit hypothesis

theorem cantorFoldNumeric_correct (leaf : Nat → Nat)
    (node : Nat → Nat → Nat) (number : Nat) :
    cantorFoldNumeric leaf node number =
      cantorTreeFold leaf node (cantorTreeOf number) := by
  exact cantorFoldTable_sound leaf node (number + 1) number (by omega)

theorem cantorFoldValue_primrec (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (leafPrimitive : Primrec leaf) (nodePrimitive : Primrec₂ node) :
    Primrec₂ (fun (number : Nat) (table : List Nat) =>
      cantorFoldValue leaf node table number) := by
  have half : Primrec (fun input : Nat × List Nat => input.1 / 2) :=
    Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
  have parity : PrimrecPred (fun input : Nat × List Nat =>
      input.1 % 2 = 0) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.const 0)
  have leftIndex : Primrec (fun input : Nat × List Nat =>
      cantorLeft (input.1 / 2)) := cantorLeft_primrec.comp half
  have rightIndex : Primrec (fun input : Nat × List Nat =>
      cantorRight (input.1 / 2)) := cantorRight_primrec.comp half
  have leftValue : Primrec (fun input : Nat × List Nat =>
      input.2[cantorLeft (input.1 / 2)]?.getD 0) :=
    Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp Primrec.snd leftIndex)
  have rightValue : Primrec (fun input : Nat × List Nat =>
      input.2[cantorRight (input.1 / 2)]?.getD 0) :=
    Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp Primrec.snd rightIndex)
  have branch : Primrec (fun input : Nat × List Nat =>
      cantorFoldValue leaf node input.2 input.1) :=
    (Primrec.ite parity (leafPrimitive.comp half)
      (nodePrimitive.comp leftValue rightValue)).of_eq
        (fun _ => rfl)
  exact branch.to₂

theorem cantorFoldTable_primrec (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (leafPrimitive : Primrec leaf) (nodePrimitive : Primrec₂ node) :
    Primrec (cantorFoldTable leaf node) := by
  have value : Primrec₂ (fun (number : Nat) (table : List Nat) =>
      cantorFoldValue leaf node table number) :=
    cantorFoldValue_primrec leaf node leafPrimitive nodePrimitive
  have step : Primrec₂ (fun (number : Nat) (table : List Nat) =>
      table ++ [cantorFoldValue leaf node table number]) :=
    Primrec.list_concat.comp₂ Primrec₂.right value
  exact (Primrec.nat_rec₁ ([] : List Nat) step).of_eq (fun _ => rfl)

theorem cantorFoldNumeric_primrec (leaf : Nat → Nat) (node : Nat → Nat → Nat)
    (leafPrimitive : Primrec leaf) (nodePrimitive : Primrec₂ node) :
    Primrec (cantorFoldNumeric leaf node) := by
  have table : Primrec (fun number : Nat =>
      cantorFoldTable leaf node (number + 1)) :=
    (cantorFoldTable_primrec leaf node leafPrimitive nodePrimitive).comp
      (Primrec.succ.comp Primrec.id)
  exact (Primrec.option_getD_default.comp
    (Primrec.list_getElem?.comp table Primrec.id)).of_eq (fun _ => rfl)

#print axioms cantorFoldNumeric_correct
#print axioms cantorFoldNumeric_primrec

end Kafes.Aritmetik
