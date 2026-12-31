import Aritmetik.Ilkel
import Lean.Elab.Tactic.Omega

namespace Kafes.Aritmetik

def triangular (number : Nat) : Nat :=
  number.rec 0 (fun index previous => previous + index + 1)

theorem triangular_zero : triangular 0 = 0 := rfl

theorem triangular_succ (number : Nat) :
    triangular (number + 1) = triangular number + number + 1 := rfl

def cantorPair (first second : Nat) : Nat :=
  triangular (first + second) + second

def cantorIndex (number : Nat) : Nat :=
  number.rec 0 (fun index previous =>
    if index + 1 = triangular (previous + 1) then previous + 1 else previous)

theorem cantorIndex_zero : cantorIndex 0 = 0 := rfl

theorem cantorIndex_succ (number : Nat) :
    cantorIndex (number + 1) =
      if number + 1 = triangular (cantorIndex number + 1)
      then cantorIndex number + 1 else cantorIndex number := rfl

def cantorRight (number : Nat) : Nat :=
  number - triangular (cantorIndex number)

def cantorLeft (number : Nat) : Nat :=
  cantorIndex number - cantorRight number

#guard cantorPair 2 3 == 18
#guard cantorIndex (cantorPair 2 3) == 5
#guard cantorLeft (cantorPair 2 3) == 2
#guard cantorRight (cantorPair 2 3) == 3

theorem triangular_mono {first second : Nat} (ordered : first ≤ second) :
    triangular first ≤ triangular second := by
  exact Nat.le_induction (le_refl (triangular first))
    (fun number _ hypothesis => by rw [triangular_succ]; omega)
    second ordered

theorem triangular_lower (number : Nat) : number ≤ triangular number := by
  induction number with
  | zero => rfl
  | succ number hypothesis =>
      rw [triangular_succ]
      omega

theorem cantorIndex_interval (number : Nat) :
    triangular (cantorIndex number) ≤ number ∧
      number < triangular (cantorIndex number + 1) := by
  induction number with
  | zero =>
      simp [cantorIndex_zero, triangular_succ, triangular_zero]
  | succ number hypothesis =>
      by_cases boundary : number + 1 = triangular (cantorIndex number + 1)
      · rw [cantorIndex_succ, if_pos boundary]
        constructor
        · omega
        · have next := triangular_succ (cantorIndex number + 1)
          omega
      · rw [cantorIndex_succ, if_neg boundary]
        constructor
        · omega
        · omega

theorem cantorIndex_unique (number index : Nat)
    (lower : triangular index ≤ number)
    (upper : number < triangular (index + 1)) :
    cantorIndex number = index := by
  have interval := cantorIndex_interval number
  have before : index ≤ cantorIndex number := by
    by_contra notOrdered
    have opposite : cantorIndex number + 1 ≤ index := by omega
    have bound := triangular_mono opposite
    omega
  have after : cantorIndex number ≤ index := by
    by_contra notOrdered
    have opposite : index + 1 ≤ cantorIndex number := by omega
    have bound := triangular_mono opposite
    omega
  omega

theorem cantorIndex_pair (first second : Nat) :
    cantorIndex (cantorPair first second) = first + second := by
  apply cantorIndex_unique
  · simp [cantorPair]
  · rw [triangular_succ]
    unfold cantorPair
    omega

theorem cantorRight_pair (first second : Nat) :
    cantorRight (cantorPair first second) = second := by
  unfold cantorRight
  rw [cantorIndex_pair]
  simp [cantorPair]

theorem cantorLeft_pair (first second : Nat) :
    cantorLeft (cantorPair first second) = first := by
  simp [cantorLeft, cantorIndex_pair, cantorRight_pair]

theorem cantorIndex_le (number : Nat) : cantorIndex number ≤ number :=
  le_trans (triangular_lower (cantorIndex number))
    (cantorIndex_interval number).1

theorem cantorRight_le (number : Nat) : cantorRight number ≤ number :=
  Nat.sub_le _ _

theorem cantorLeft_le (number : Nat) : cantorLeft number ≤ number :=
  le_trans (Nat.sub_le _ _) (cantorIndex_le number)

theorem cantorPair_left_right (number : Nat) :
    cantorPair (cantorLeft number) (cantorRight number) = number := by
  let index := cantorIndex number
  let offset := number - triangular index
  have upper := (cantorIndex_interval number).2
  have step : triangular (cantorIndex number + 1) =
      triangular (cantorIndex number) + cantorIndex number + 1 :=
    triangular_succ (cantorIndex number)
  have bounded : offset ≤ index := by
    dsimp [offset, index]
    omega
  have recombined : index - offset + offset = index :=
    Nat.sub_add_cancel bounded
  calc
    cantorPair (cantorLeft number) (cantorRight number)
      = triangular ((index - offset) + offset) + offset := rfl
    _ = triangular index + offset := by rw [recombined]
    _ = number := by
      dsimp [offset, index]
      have lower := (cantorIndex_interval number).1
      omega

theorem triangular_primrec : Primrec triangular := by
  have step : Primrec₂ (fun (index previous : Nat) =>
      previous + index + 1) :=
    (Primrec.succ.comp₂
      (Primrec.nat_add.comp₂ Primrec₂.right Primrec₂.left)).of_eq
      (fun _ _ => rfl)
  exact (Primrec.nat_rec₁ 0 step).of_eq (fun _ => rfl)

theorem cantorPair_primrec : Primrec₂ cantorPair := by
  have summary : Primrec₂ (fun first second : Nat =>
      triangular (first + second)) :=
    triangular_primrec.comp₂ Primrec.nat_add
  exact (Primrec.nat_add.comp₂ summary Primrec₂.right).of_eq
    (fun _ _ => rfl)

theorem cantorIndex_primrec : Primrec cantorIndex := by
  have boundary : PrimrecPred (fun input : Nat × Nat =>
      input.1 + 1 = triangular (input.2 + 1)) :=
    Primrec.eq.comp
      (Primrec.succ.comp Primrec.fst)
      (triangular_primrec.comp (Primrec.succ.comp Primrec.snd))
  have step : Primrec₂ (fun (index previous : Nat) =>
      if index + 1 = triangular (previous + 1)
      then previous + 1 else previous) :=
    (Primrec.ite boundary (Primrec.succ.comp Primrec.snd)
      Primrec.snd).to₂
  exact (Primrec.nat_rec₁ 0 step).of_eq (fun _ => rfl)

theorem cantorRight_primrec : Primrec cantorRight :=
  (Primrec.nat_sub.comp Primrec.id
    (triangular_primrec.comp cantorIndex_primrec)).of_eq (fun _ => rfl)

theorem cantorLeft_primrec : Primrec cantorLeft :=
  (Primrec.nat_sub.comp cantorIndex_primrec cantorRight_primrec).of_eq
    (fun _ => rfl)

#print axioms cantorIndex_interval
#print axioms cantorLeft_pair
#print axioms cantorPair_left_right
#print axioms cantorPair_primrec
#print axioms cantorLeft_primrec

end Kafes.Aritmetik
