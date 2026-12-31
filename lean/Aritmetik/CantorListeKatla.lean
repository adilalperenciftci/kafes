import Aritmetik.CantorKatla

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

def cantorListTreeFold (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (parameter : Nat) : Tree → List Nat
  | .leaf value => leaf parameter value
  | .node first second =>
      node parameter (cantorListTreeFold leaf node parameter first)
        (cantorListTreeFold leaf node parameter second)

def cantorListFoldValue (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (parameter : Nat) (table : List (List Nat)) (number : Nat) : List Nat :=
  if number % 2 = 0 then leaf parameter (number / 2)
  else node parameter
    (table[cantorLeft (number / 2)]?.getD [])
    (table[cantorRight (number / 2)]?.getD [])

def cantorListFoldTable (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (parameter limit : Nat) : List (List Nat) :=
  limit.rec [] (fun number table =>
    table ++ [cantorListFoldValue leaf node parameter table number])

def cantorListFoldNumeric (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (parameter number : Nat) : List Nat :=
  (cantorListFoldTable leaf node parameter (number + 1))[number]?.getD []

theorem cantorListFoldTable_succ (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (parameter limit : Nat) :
    cantorListFoldTable leaf node parameter (limit + 1) =
      cantorListFoldTable leaf node parameter limit ++
        [cantorListFoldValue leaf node parameter
          (cantorListFoldTable leaf node parameter limit) limit] := rfl

theorem cantorListFoldTable_length (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (parameter limit : Nat) :
    (cantorListFoldTable leaf node parameter limit).length = limit := by
  induction limit with
  | zero => rfl
  | succ limit hypothesis =>
      change (cantorListFoldTable leaf node parameter limit ++
        [cantorListFoldValue leaf node parameter
          (cantorListFoldTable leaf node parameter limit) limit]).length =
        limit + 1
      simp only [List.length_append, List.length_singleton, hypothesis]

theorem cantorListFoldValue_sound (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (parameter : Nat) (table : List (List Nat)) (number : Nat)
    (previous : ∀ index, index < number →
      table[index]?.getD [] =
        cantorListTreeFold leaf node parameter (cantorTreeOf index)) :
    cantorListFoldValue leaf node parameter table number =
      cantorListTreeFold leaf node parameter (cantorTreeOf number) := by
  by_cases even : number % 2 = 0
  · rw [cantorListFoldValue, cantorTreeOf]
    simp [even, cantorListTreeFold]
  · have half : number / 2 < number := by omega
    have leftBound : cantorLeft (number / 2) < number :=
      lt_of_le_of_lt (cantorLeft_le _) half
    have rightBound : cantorRight (number / 2) < number :=
      lt_of_le_of_lt (cantorRight_le _) half
    rw [cantorListFoldValue, cantorTreeOf]
    simp only [even, ite_false, cantorListTreeFold,
      previous _ leftBound, previous _ rightBound]

theorem cantorListFoldTable_sound (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (parameter limit : Nat) :
    ∀ index, index < limit →
      (cantorListFoldTable leaf node parameter limit)[index]?.getD [] =
        cantorListTreeFold leaf node parameter (cantorTreeOf index) := by
  induction limit with
  | zero =>
      intro index smaller
      omega
  | succ limit hypothesis =>
      intro index smaller
      by_cases old : index < limit
      · change (cantorListFoldTable leaf node parameter limit ++
          [cantorListFoldValue leaf node parameter
            (cantorListFoldTable leaf node parameter limit) limit])[index]?.getD [] =
            cantorListTreeFold leaf node parameter (cantorTreeOf index)
        rw [List.getElem?_append_left
          (by rw [cantorListFoldTable_length]; exact old)]
        exact hypothesis index old
      · have same : index = limit := by omega
        subst index
        have hit :
            (cantorListFoldTable leaf node parameter (limit + 1))[limit]? =
              some (cantorListFoldValue leaf node parameter
                (cantorListFoldTable leaf node parameter limit) limit) := by
          simpa only [cantorListFoldTable_succ,
            cantorListFoldTable_length] using
            (List.getElem?_concat_length
              (l := cantorListFoldTable leaf node parameter limit)
              (a := cantorListFoldValue leaf node parameter
                (cantorListFoldTable leaf node parameter limit) limit))
        rw [hit]
        simpa only [Option.getD_some] using
          cantorListFoldValue_sound leaf node parameter
            (cantorListFoldTable leaf node parameter limit) limit hypothesis

theorem cantorListFoldNumeric_correct (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (parameter number : Nat) :
    cantorListFoldNumeric leaf node parameter number =
      cantorListTreeFold leaf node parameter (cantorTreeOf number) :=
  cantorListFoldTable_sound leaf node parameter (number + 1)
    number (by omega)

theorem cantorListFoldValue_primrec (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (leafPrimitive : Primrec₂ leaf)
    (nodePrimitive : Primrec (fun input : Nat × List Nat × List Nat =>
      node input.1 input.2.1 input.2.2)) :
    Primrec (fun input : Nat × Nat × List (List Nat) =>
      cantorListFoldValue leaf node input.1 input.2.2 input.2.1) := by
  have parameter : Primrec (fun input : Nat × Nat × List (List Nat) =>
      input.1) := Primrec.fst
  have number : Primrec (fun input : Nat × Nat × List (List Nat) =>
      input.2.1) := Primrec.fst.comp Primrec.snd
  have table : Primrec (fun input : Nat × Nat × List (List Nat) =>
      input.2.2) := Primrec.snd.comp Primrec.snd
  have half : Primrec (fun input : Nat × Nat × List (List Nat) =>
      input.2.1 / 2) :=
    Primrec.nat_div.comp number (Primrec.const 2)
  have parity : PrimrecPred (fun input : Nat × Nat × List (List Nat) =>
      input.2.1 % 2 = 0) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp number (Primrec.const 2))
      (Primrec.const 0)
  have leftIndex : Primrec (fun input : Nat × Nat × List (List Nat) =>
      cantorLeft (input.2.1 / 2)) := cantorLeft_primrec.comp half
  have rightIndex : Primrec (fun input : Nat × Nat × List (List Nat) =>
      cantorRight (input.2.1 / 2)) := cantorRight_primrec.comp half
  have leftValue : Primrec (fun input : Nat × Nat × List (List Nat) =>
      input.2.2[cantorLeft (input.2.1 / 2)]?.getD []) :=
    Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp table leftIndex)
  have rightValue : Primrec (fun input : Nat × Nat × List (List Nat) =>
      input.2.2[cantorRight (input.2.1 / 2)]?.getD []) :=
    Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp table rightIndex)
  have nodeInput : Primrec (fun input : Nat × Nat × List (List Nat) =>
      (input.1, input.2.2[cantorLeft (input.2.1 / 2)]?.getD [],
        input.2.2[cantorRight (input.2.1 / 2)]?.getD [])) :=
    Primrec.pair parameter (Primrec.pair leftValue rightValue)
  exact (Primrec.ite parity
    (leafPrimitive.comp parameter half)
    (nodePrimitive.comp nodeInput)).of_eq (fun _ => rfl)

theorem cantorListFoldTable_primrec (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (leafPrimitive : Primrec₂ leaf)
    (nodePrimitive : Primrec (fun input : Nat × List Nat × List Nat =>
      node input.1 input.2.1 input.2.2)) :
    Primrec₂ (fun parameter limit : Nat =>
      cantorListFoldTable leaf node parameter limit) := by
  have value : Primrec₂ (fun (parameter : Nat)
      (state : Nat × List (List Nat)) =>
      cantorListFoldValue leaf node parameter state.2 state.1) :=
    (cantorListFoldValue_primrec leaf node
      leafPrimitive nodePrimitive).to₂
  have step : Primrec₂ (fun (parameter : Nat)
      (state : Nat × List (List Nat)) =>
      state.2 ++ [cantorListFoldValue leaf node
        parameter state.2 state.1]) :=
    Primrec.list_concat.comp₂ (Primrec.snd.comp₂ Primrec₂.right) value
  exact (Primrec.nat_rec (Primrec.const ([] : List (List Nat))) step).of_eq
    (fun _ _ => rfl)

theorem cantorListFoldNumeric_primrec (leaf : Nat → Nat → List Nat)
    (node : Nat → List Nat → List Nat → List Nat)
    (leafPrimitive : Primrec₂ leaf)
    (nodePrimitive : Primrec (fun input : Nat × List Nat × List Nat =>
      node input.1 input.2.1 input.2.2)) :
    Primrec₂ (cantorListFoldNumeric leaf node) := by
  have table : Primrec₂ (fun parameter number : Nat =>
      cantorListFoldTable leaf node parameter (number + 1)) :=
    (cantorListFoldTable_primrec leaf node
      leafPrimitive nodePrimitive).comp₂ Primrec₂.left
        (Primrec.succ.comp₂ Primrec₂.right)
  exact (Primrec.option_getD_default.comp₂
    (Primrec.list_getElem?.comp₂ table Primrec₂.right)).of_eq
      (fun _ _ => rfl)

#print axioms cantorListFoldNumeric_correct
#print axioms cantorListFoldNumeric_primrec

end Kafes.Aritmetik
