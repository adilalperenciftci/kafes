import Aritmetik.Ilkel
import Cekirdek.SayiLob
import Mathlib.Tactic.Ring

namespace Kafes.Aritmetik

def leftStepState (state : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (state.1 / 4,
    state.2.1 + state.2.2 * (state.1 % 2),
    2 * state.2.2)

def leftIter (input fuel : Nat) : Nat × Nat × Nat :=
  fuel.rec (input, 0, 1) (fun _ state => leftStepState state)

theorem leftIter_succ (input fuel : Nat) :
    leftIter input (fuel + 1) = leftStepState (leftIter input fuel) := by
  rfl

#guard (leftIter 16 1).2.1 != Kafes.Sayi.left 16
#guard (List.range 50).all (fun input =>
  (leftIter input input).2.1 == Kafes.Sayi.left input)

theorem leftIter_remaining (input fuel : Nat) :
    (leftIter input fuel).1 ≤ input - fuel := by
  induction fuel with
  | zero => simp [leftIter]
  | succ fuel hypothesis =>
      rw [leftIter_succ]
      change (leftIter input fuel).1 / 4 ≤ input - (fuel + 1)
      omega

theorem leftIter_invariant (input fuel : Nat) :
    (leftIter input fuel).2.1 +
        (leftIter input fuel).2.2 * Kafes.Sayi.left (leftIter input fuel).1 =
      Kafes.Sayi.left input := by
  induction fuel with
  | zero => simp [leftIter]
  | succ fuel hypothesis =>
      rw [leftIter_succ]
      simp only [leftStepState]
      calc
        ((leftIter input fuel).2.1 +
            (leftIter input fuel).2.2 * ((leftIter input fuel).1 % 2)) +
            (2 * (leftIter input fuel).2.2) *
              Kafes.Sayi.left ((leftIter input fuel).1 / 4)
          = (leftIter input fuel).2.1 + (leftIter input fuel).2.2 *
              ((leftIter input fuel).1 % 2 +
                2 * Kafes.Sayi.left ((leftIter input fuel).1 / 4)) := by ring
        _ = (leftIter input fuel).2.1 + (leftIter input fuel).2.2 *
              Kafes.Sayi.left (leftIter input fuel).1 := by
          rw [Kafes.Sayi.left_step (leftIter input fuel).1]
        _ = Kafes.Sayi.left input := hypothesis

theorem leftIter_correct (input : Nat) :
    (leftIter input input).2.1 = Kafes.Sayi.left input := by
  have remaining : (leftIter input input).1 = 0 := by
    have bound := leftIter_remaining input input
    omega
  have invariant := leftIter_invariant input input
  simp [remaining, Kafes.Sayi.left_zero] at invariant
  exact invariant

theorem leftStepState_primrec : Primrec leftStepState := by
  have current : Primrec (fun state : Nat × Nat × Nat => state.1) :=
    Primrec.fst
  have accumulator : Primrec (fun state : Nat × Nat × Nat => state.2.1) :=
    Primrec.fst.comp Primrec.snd
  have weight : Primrec (fun state : Nat × Nat × Nat => state.2.2) :=
    Primrec.snd.comp Primrec.snd
  have quarter : Primrec (fun state : Nat × Nat × Nat => state.1 / 4) :=
    Primrec.nat_div.comp current (Primrec.const 4)
  have bit : Primrec (fun state : Nat × Nat × Nat => state.1 % 2) :=
    Primrec.nat_mod.comp current (Primrec.const 2)
  have weighted : Primrec (fun state : Nat × Nat × Nat =>
      state.2.2 * (state.1 % 2)) :=
    Primrec.nat_mul.comp weight bit
  have nextAccumulator : Primrec (fun state : Nat × Nat × Nat =>
      state.2.1 + state.2.2 * (state.1 % 2)) :=
    Primrec.nat_add.comp accumulator weighted
  have nextWeight : Primrec (fun state : Nat × Nat × Nat =>
      2 * state.2.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) weight
  exact (Primrec.pair quarter (Primrec.pair nextAccumulator nextWeight)).of_eq
    (fun _ => rfl)

theorem sayi_left_primrec : Primrec Kafes.Sayi.left := by
  have initial : Primrec (fun input : Nat =>
      ((input, (0, 1)) : Nat × Nat × Nat)) :=
    Primrec.pair Primrec.id (Primrec.const (0, 1))
  have update : Primrec₂
      (fun (_ : Nat) (indexState : Nat × (Nat × Nat × Nat)) =>
        leftStepState indexState.2) :=
    leftStepState_primrec.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
  have iterations : Primrec (fun input : Nat => leftIter input input) := by
    exact (Primrec.nat_rec' Primrec.id initial update).of_eq (fun _ => rfl)
  have result : Primrec (fun input : Nat => (leftIter input input).2.1) :=
    (Primrec.fst.comp Primrec.snd).comp iterations
  exact result.of_eq leftIter_correct

def rightStepState (state : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (state.1 / 4,
    state.2.1 + state.2.2 * (state.1 / 2 % 2),
    2 * state.2.2)

def rightIter (input fuel : Nat) : Nat × Nat × Nat :=
  fuel.rec (input, 0, 1) (fun _ state => rightStepState state)

theorem rightIter_succ (input fuel : Nat) :
    rightIter input (fuel + 1) = rightStepState (rightIter input fuel) := by
  rfl

#guard (rightIter 8 1).2.1 != Kafes.Sayi.right 8
#guard (List.range 50).all (fun input =>
  (rightIter input input).2.1 == Kafes.Sayi.right input)

theorem rightIter_remaining (input fuel : Nat) :
    (rightIter input fuel).1 ≤ input - fuel := by
  induction fuel with
  | zero => simp [rightIter]
  | succ fuel hypothesis =>
      rw [rightIter_succ]
      change (rightIter input fuel).1 / 4 ≤ input - (fuel + 1)
      omega

theorem rightIter_invariant (input fuel : Nat) :
    (rightIter input fuel).2.1 +
        (rightIter input fuel).2.2 * Kafes.Sayi.right (rightIter input fuel).1 =
      Kafes.Sayi.right input := by
  induction fuel with
  | zero => simp [rightIter]
  | succ fuel hypothesis =>
      rw [rightIter_succ]
      simp only [rightStepState]
      calc
        ((rightIter input fuel).2.1 +
            (rightIter input fuel).2.2 * ((rightIter input fuel).1 / 2 % 2)) +
            (2 * (rightIter input fuel).2.2) *
              Kafes.Sayi.right ((rightIter input fuel).1 / 4)
          = (rightIter input fuel).2.1 + (rightIter input fuel).2.2 *
              ((rightIter input fuel).1 / 2 % 2 +
                2 * Kafes.Sayi.right ((rightIter input fuel).1 / 4)) := by ring
        _ = (rightIter input fuel).2.1 + (rightIter input fuel).2.2 *
              Kafes.Sayi.right (rightIter input fuel).1 := by
          rw [Kafes.Sayi.right_step (rightIter input fuel).1]
        _ = Kafes.Sayi.right input := hypothesis

theorem rightIter_correct (input : Nat) :
    (rightIter input input).2.1 = Kafes.Sayi.right input := by
  have remaining : (rightIter input input).1 = 0 := by
    have bound := rightIter_remaining input input
    omega
  have invariant := rightIter_invariant input input
  simp [remaining, Kafes.Sayi.right_zero] at invariant
  exact invariant

theorem rightStepState_primrec : Primrec rightStepState := by
  have current : Primrec (fun state : Nat × Nat × Nat => state.1) :=
    Primrec.fst
  have accumulator : Primrec (fun state : Nat × Nat × Nat => state.2.1) :=
    Primrec.fst.comp Primrec.snd
  have weight : Primrec (fun state : Nat × Nat × Nat => state.2.2) :=
    Primrec.snd.comp Primrec.snd
  have quarter : Primrec (fun state : Nat × Nat × Nat => state.1 / 4) :=
    Primrec.nat_div.comp current (Primrec.const 4)
  have half : Primrec (fun state : Nat × Nat × Nat => state.1 / 2) :=
    Primrec.nat_div.comp current (Primrec.const 2)
  have bit : Primrec (fun state : Nat × Nat × Nat => state.1 / 2 % 2) :=
    Primrec.nat_mod.comp half (Primrec.const 2)
  have weighted : Primrec (fun state : Nat × Nat × Nat =>
      state.2.2 * (state.1 / 2 % 2)) :=
    Primrec.nat_mul.comp weight bit
  have nextAccumulator : Primrec (fun state : Nat × Nat × Nat =>
      state.2.1 + state.2.2 * (state.1 / 2 % 2)) :=
    Primrec.nat_add.comp accumulator weighted
  have nextWeight : Primrec (fun state : Nat × Nat × Nat =>
      2 * state.2.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) weight
  exact (Primrec.pair quarter (Primrec.pair nextAccumulator nextWeight)).of_eq
    (fun _ => rfl)

theorem sayi_right_primrec : Primrec Kafes.Sayi.right := by
  have initial : Primrec (fun input : Nat =>
      ((input, (0, 1)) : Nat × Nat × Nat)) :=
    Primrec.pair Primrec.id (Primrec.const (0, 1))
  have update : Primrec₂
      (fun (_ : Nat) (indexState : Nat × (Nat × Nat × Nat)) =>
        rightStepState indexState.2) :=
    rightStepState_primrec.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
  have iterations : Primrec (fun input : Nat => rightIter input input) := by
    exact (Primrec.nat_rec' Primrec.id initial update).of_eq (fun _ => rfl)
  have result : Primrec (fun input : Nat => (rightIter input input).2.1) :=
    (Primrec.fst.comp Primrec.snd).comp iterations
  exact result.of_eq rightIter_correct

#guard (List.range 500).all (fun number =>
  Kafes.Sayi.pair (Kafes.Sayi.left number) (Kafes.Sayi.right number) == number)

theorem sayi_pair_step (first second : Nat) :
    Kafes.Sayi.pair first second =
      first % 2 + 2 * (second % 2) +
        4 * Kafes.Sayi.pair (first / 2) (second / 2) := by
  by_cases bothZero : first = 0 ∧ second = 0
  · obtain ⟨rfl, rfl⟩ := bothZero
    simp [Kafes.Sayi.pair]
  · rw [Kafes.Sayi.pair]
    simp [bothZero]

theorem sayi_pair_left_right (number : Nat) :
    Kafes.Sayi.pair (Kafes.Sayi.left number)
      (Kafes.Sayi.right number) = number := by
  induction number using Nat.strongRecOn with
  | ind number hypothesis =>
      by_cases zero : number = 0
      · subst number
        simp [Kafes.Sayi.left_zero, Kafes.Sayi.right_zero, Kafes.Sayi.pair]
      have smaller : number / 4 < number := by omega
      have leftStep := Kafes.Sayi.left_step number
      have rightStep := Kafes.Sayi.right_step number
      have leftBit : Kafes.Sayi.left number % 2 = number % 2 := by omega
      have rightBit : Kafes.Sayi.right number % 2 = number / 2 % 2 := by omega
      have leftTail : Kafes.Sayi.left number / 2 =
          Kafes.Sayi.left (number / 4) := by omega
      have rightTail : Kafes.Sayi.right number / 2 =
          Kafes.Sayi.right (number / 4) := by omega
      calc
        Kafes.Sayi.pair (Kafes.Sayi.left number)
            (Kafes.Sayi.right number)
          = Kafes.Sayi.left number % 2 +
              2 * (Kafes.Sayi.right number % 2) +
              4 * Kafes.Sayi.pair (Kafes.Sayi.left number / 2)
                (Kafes.Sayi.right number / 2) :=
            sayi_pair_step _ _
        _ = number % 2 + 2 * (number / 2 % 2) +
            4 * (number / 4) := by
          rw [leftBit, rightBit, leftTail, rightTail,
            hypothesis (number / 4) smaller]
        _ = number := by omega

theorem sayi_pair_graph (first second candidate : Nat) :
    Kafes.Sayi.pair first second = candidate ↔
      Kafes.Sayi.left candidate = first ∧
        Kafes.Sayi.right candidate = second := by
  constructor
  · intro same
    subst candidate
    exact Kafes.Sayi.unpair first second
  · rintro ⟨left, right⟩
    have inverted := sayi_pair_left_right candidate
    rw [left, right] at inverted
    exact inverted

def pairBound (size : Nat) : Nat :=
  size.rec 4 (fun _ previous => 4 * previous + 4)

theorem pairBound_step (size : Nat) :
    pairBound (size + 1) = 4 * pairBound size + 4 := by rfl

theorem pairBound_mono {less more : Nat} (ordered : less ≤ more) :
    pairBound less ≤ pairBound more := by
  exact Nat.le_induction (le_refl (pairBound less))
    (fun size _ hypothesis =>
      le_trans hypothesis (by rw [pairBound_step]; omega)) more ordered

theorem sayi_pair_le_bound (first second : Nat) :
    Kafes.Sayi.pair first second ≤ pairBound (first + second) := by
  induction sumEquals : first + second using Nat.strongRecOn generalizing first second with
  | ind total hypothesis =>
      by_cases bothZero : first = 0 ∧ second = 0
      · obtain ⟨rfl, rfl⟩ := bothZero
        simp [Kafes.Sayi.pair, pairBound]
      have smaller : first / 2 + second / 2 < total := by omega
      have recursive := hypothesis (first / 2 + second / 2) smaller
        (first / 2) (second / 2) rfl
      have lower : first / 2 + second / 2 ≤ first + second - 1 := by omega
      have bounded := pairBound_mono lower
      have next : pairBound (first + second) =
          4 * pairBound (first + second - 1) + 4 := by
        calc
          pairBound (first + second) =
              pairBound ((first + second - 1) + 1) := by congr 1; omega
          _ = 4 * pairBound (first + second - 1) + 4 := pairBound_step _
      rw [← sumEquals, sayi_pair_step first second, next]
      omega

theorem pairBound_primrec : Primrec pairBound := by
  have step : Primrec₂ (fun (_ : Nat) (previous : Nat) =>
      4 * previous + 4) :=
    (Primrec.nat_add.comp₂
      (Primrec.nat_mul.comp₂ (Primrec₂.const 4) Primrec₂.right)
      (Primrec₂.const 4)).of_eq (fun _ _ => rfl)
  exact (Primrec.nat_rec₁ 4 step).of_eq (fun _ => rfl)

theorem sayi_pair_primrec : Primrec₂ Kafes.Sayi.pair := by
  have leftPredicate : PrimrecPred
      (fun datum : (Nat × Nat) × Nat =>
        Kafes.Sayi.left datum.2 = datum.1.1) :=
    Primrec.eq.comp (sayi_left_primrec.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)
  have rightPredicate : PrimrecPred
      (fun datum : (Nat × Nat) × Nat =>
        Kafes.Sayi.right datum.2 = datum.1.2) :=
    Primrec.eq.comp (sayi_right_primrec.comp Primrec.snd)
      (Primrec.snd.comp Primrec.fst)
  have graph : PrimrecRel (fun (inputs : Nat × Nat) (candidate : Nat) =>
      Kafes.Sayi.pair inputs.1 inputs.2 = candidate) := by
    have relation : PrimrecRel (fun (inputs : Nat × Nat) (candidate : Nat) =>
        Kafes.Sayi.left candidate = inputs.1 ∧
          Kafes.Sayi.right candidate = inputs.2) :=
      (leftPredicate.and rightPredicate).primrecRel
    exact relation.of_eq (fun inputs candidate =>
      (sayi_pair_graph inputs.1 inputs.2 candidate).symm)
  have bounded : Primrec.PrimrecBounded (fun inputs : Nat × Nat =>
      Kafes.Sayi.pair inputs.1 inputs.2) := by
    have size : Primrec (fun inputs : Nat × Nat => inputs.1 + inputs.2) :=
      Primrec.nat_add.comp Primrec.fst Primrec.snd
    refine ⟨fun inputs => pairBound (inputs.1 + inputs.2),
      pairBound_primrec.comp size, ?_⟩
    rintro ⟨first, second⟩
    change Kafes.Sayi.pair first second ≤ pairBound (first + second)
    exact sayi_pair_le_bound first second
  exact (Primrec.of_graph bounded graph).to₂

#guard (List.range 500).all (fun number =>
  (Kafes.Sayi.treeOf number).code == number)

theorem tree_code_of (number : Nat) :
    (Kafes.Sayi.treeOf number).code = number := by
  induction number using Nat.strongRecOn with
  | ind number hypothesis =>
      by_cases even : number % 2 = 0
      · rw [Kafes.Sayi.treeOf]
        simp only [even, ↓reduceIte, Kafes.Sayi.Tree.code]
        omega
      · have half : number / 2 < number := by omega
        have smallerLeft : Kafes.Sayi.left (number / 2) < number :=
          lt_of_le_of_lt (Kafes.Sayi.left_le _) half
        have smallerRight : Kafes.Sayi.right (number / 2) < number :=
          lt_of_le_of_lt (Kafes.Sayi.right_le _) half
        rw [Kafes.Sayi.treeOf]
        simp only [even, ↓reduceIte, Kafes.Sayi.Tree.code,
          hypothesis _ smallerLeft, hypothesis _ smallerRight,
          sayi_pair_left_right]
        omega

instance treeEncodable : Encodable Kafes.Sayi.Tree where
  encode := Kafes.Sayi.Tree.code
  decode := fun number => some (Kafes.Sayi.treeOf number)
  encodek := fun tree => by
    exact congrArg some (Kafes.Sayi.treeOf_code tree)

instance treePrimcodable : Primcodable Kafes.Sayi.Tree where
  __ := treeEncodable
  prim := by
    refine Nat.Primrec.succ.of_eq ?_
    intro number
    change number + 1 = (Kafes.Sayi.treeOf number).code + 1
    rw [tree_code_of]

theorem tree_code_primrec : Primrec Kafes.Sayi.Tree.code :=
  Primrec.encode.of_eq (fun _ => rfl)

theorem tree_of_primrec : Primrec Kafes.Sayi.treeOf := by
  have decode : Primrec (fun number : Nat =>
      some (Kafes.Sayi.treeOf number)) :=
    Primrec.decode.of_eq (fun _ => rfl)
  exact Primrec.option_some_iff.mp decode

#print axioms leftIter_correct
#print axioms sayi_left_primrec
#print axioms rightIter_correct
#print axioms sayi_right_primrec
#print axioms sayi_pair_graph
#print axioms sayi_pair_primrec
#print axioms tree_code_of
#print axioms tree_of_primrec

end Kafes.Aritmetik
