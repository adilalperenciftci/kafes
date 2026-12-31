import Cekirdek.Gecis
import Cekirdek.Ornek

namespace Kafes.Finite

structure Mask where
  ff : Bool
  ft : Bool
  tf : Bool
  tt : Bool
  deriving DecidableEq, BEq, Repr

def Mask.contains (mask : Mask) : Bool → Bool → Bool
  | false, false => mask.ff
  | false, true => mask.ft
  | true, false => mask.tf
  | true, true => mask.tt

def allMasks : List Mask :=
  ([false, true] : List Bool).flatMap fun ff =>
    ([false, true] : List Bool).flatMap fun ft =>
      ([false, true] : List Bool).flatMap fun tf =>
        ([false, true] : List Bool).map fun tt => ⟨ff, ft, tf, tt⟩

theorem allMasks_complete (mask : Mask) : mask ∈ allMasks := by
  rcases mask with ⟨ff, ft, tf, tt⟩
  cases ff <;> cases ft <;> cases tf <;> cases tt <;> simp [allMasks]

def everyBit (predicate : Bool → Bool) : Bool :=
  predicate false && predicate true

theorem everyBit_iff (predicate : Bool → Bool) :
    everyBit predicate = true ↔ ∀ value, predicate value = true := by
  simp only [everyBit, Bool.and_eq_true, Bool.forall_bool]

def checkPair (program : Program Bool Bool Bool Bool) (mask : Mask)
    (left right input secretLeft secretRight : Bool) : Bool :=
  if mask.contains left right then
    decide ((program.step left input secretLeft).2 =
      (program.step right input secretRight).2) &&
      mask.contains (program.step left input secretLeft).1
        (program.step right input secretRight).1
  else true

theorem checkPair_iff (program : Program Bool Bool Bool Bool) (mask : Mask)
    (left right input secretLeft secretRight : Bool) :
    checkPair program mask left right input secretLeft secretRight = true ↔
      (mask.contains left right = true →
        (program.step left input secretLeft).2 =
          (program.step right input secretRight).2 ∧
          mask.contains (program.step left input secretLeft).1
            (program.step right input secretRight).1 = true) := by
  cases relation : mask.contains left right with
  | false => simp [checkPair, relation]
  | true => simp [checkPair, relation, Bool.and_eq_true]

def checkClosed (program : Program Bool Bool Bool Bool) (mask : Mask) : Bool :=
  everyBit fun left => everyBit fun right =>
    everyBit fun input => everyBit fun secretLeft =>
      everyBit fun secretRight =>
        checkPair program mask left right input secretLeft secretRight

theorem checkClosed_iff (program : Program Bool Bool Bool Bool) (mask : Mask) :
    checkClosed program mask = true ↔
      Valid program (fun left right => mask.contains left right = true) := by
  simp only [checkClosed, everyBit_iff, checkPair_iff, Valid]
  constructor
  · intro checked left right related input secretLeft secretRight
    exact checked left right input secretLeft secretRight related
  · intro valid left right input secretLeft secretRight related
    exact valid left right related input secretLeft secretRight

def checkProgram (program : Program Bool Bool Bool Bool) : Bool :=
  allMasks.any fun mask => mask.contains false false && checkClosed program mask

def bit (code index : Nat) : Bool := (code >>> index) % 2 == 1

def maskFromNat (code : Nat) : Mask :=
  ⟨bit code 0, bit code 1, bit code 2, bit code 3⟩

def table (code : Nat) : Program Bool Bool Bool Bool :=
  { step := fun state input hidden =>
      let (next, output) := Toy.decode code
        (if state then 1 else 0) (if input then 1 else 0)
        (if hidden then 1 else 0)
      (next == 1, output == 1) }

noncomputable def encodeRelation (relation : Bool → Bool → Prop) : Mask := by
  classical
  exact {
    ff := decide (relation false false)
    ft := decide (relation false true)
    tf := decide (relation true false)
    tt := decide (relation true true) }

theorem encodeRelation_iff (relation : Bool → Bool → Prop) (left right : Bool) :
    (encodeRelation relation).contains left right = true ↔ relation left right := by
  classical
  cases left <;> cases right <;> simp [encodeRelation, Mask.contains]

theorem checkProgram_iff_certificate (program : Program Bool Bool Bool Bool) :
    checkProgram program = true ↔
      ∃ relation : Bool → Bool → Prop,
        Valid program relation ∧ relation false false := by
  constructor
  · intro accepted
    obtain ⟨mask, _, validMask⟩ := List.any_eq_true.mp accepted
    obtain ⟨initial, closed⟩ := Bool.and_eq_true_iff.mp validMask
    exact ⟨fun left right => mask.contains left right = true,
      (checkClosed_iff program mask).mp closed, initial⟩
  · rintro ⟨relation, valid, initial⟩
    let mask := encodeRelation relation
    apply List.any_eq_true.mpr
    refine ⟨mask, allMasks_complete mask, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · exact (encodeRelation_iff relation false false).2 initial
    · apply (checkClosed_iff program mask).2
      intro left right related input secretLeft secretRight
      have preserved := valid left right
        ((encodeRelation_iff relation left right).1 related)
        input secretLeft secretRight
      exact ⟨preserved.1,
        (encodeRelation_iff relation _ _).2 preserved.2⟩

theorem checkProgram_iff_safe (program : Program Bool Bool Bool Bool) :
    checkProgram program = true ↔
      ObservationallyEqual program false false := by
  constructor
  · intro accepted
    obtain ⟨relation, valid, initial⟩ :=
      (checkProgram_iff_certificate program).mp accepted
    exact valid_observationally_equal program relation valid _ _ initial
  · intro safe
    exact (checkProgram_iff_certificate program).2
      ⟨ObservationallyEqual program, observationally_equal_valid program, safe⟩

theorem table_checked_iff_safe (code : Nat) :
    checkProgram (table code) = true ↔
      ObservationallyEqual (table code) false false :=
  checkProgram_iff_safe (table code)

theorem table_old_verified : checkProgram (table 43710) = true := by
  decide +kernel

theorem table_new_verified : checkProgram (table 17930) = true := by
  decide +kernel

theorem both_tables_semantically_safe :
    ObservationallyEqual (table 43710) false false ∧
      ObservationallyEqual (table 17930) false false :=
  ⟨(table_checked_iff_safe 43710).mp table_old_verified,
    (table_checked_iff_safe 17930).mp table_new_verified⟩

theorem migrated_tables_leak :
    ∃ leftState rightState : Bool,
      (table 43710).step false false false = (leftState, true) ∧
      (table 43710).step false false true = (rightState, true) ∧
      ¬ ObservationallyEqual (table 17930) leftState rightState := by
  refine ⟨false, true, by decide, by decide, ?_⟩
  intro equal
  have unequal :
      outputs (table 17930) false
          (leftInputs [(false, false, true)]) ≠
        outputs (table 17930) true
          (rightInputs [(false, false, true)]) := by decide
  exact unequal (equal _)

def checkBridge (old new : Mask) (migration : Bool → Bool) : Bool :=
  everyBit fun left => everyBit fun right =>
    if old.contains left right then
      new.contains (migration left) (migration right)
    else true

theorem checkBridge_iff (old new : Mask) (migration : Bool → Bool) :
    checkBridge old new migration = true ↔
      ∀ left right, old.contains left right = true →
        new.contains (migration left) (migration right) = true := by
  simp only [checkBridge, everyBit_iff]
  constructor
  · intro checked left right related
    have one := checked left right
    simpa [related] using one
  · intro bridge left right
    cases related : old.contains left right with
    | false => simp
    | true => simpa [related] using bridge left right related

def checkUpdate (oldProgram newProgram : Program Bool Bool Bool Bool)
    (oldMask newMask : Mask) (migration : Bool → Bool) : Bool :=
  checkClosed oldProgram oldMask && checkClosed newProgram newMask &&
    checkBridge oldMask newMask migration

theorem checkUpdate_sound (oldProgram newProgram : Program Bool Bool Bool Bool)
    (oldMask newMask : Mask) (migration : Bool → Bool)
    (accepted : checkUpdate oldProgram newProgram oldMask newMask migration = true) :
    Valid newProgram (fun left right => newMask.contains left right = true) ∧
      ∀ left right, oldMask.contains left right = true →
        newMask.contains (migration left) (migration right) = true := by
  have both :
      (checkClosed oldProgram oldMask && checkClosed newProgram newMask) = true ∧
        checkBridge oldMask newMask migration = true :=
    Bool.and_eq_true_iff.mp accepted
  have newClosed := (Bool.and_eq_true_iff.mp both.1).2
  have bridged := both.2
  exact ⟨(checkClosed_iff newProgram newMask).mp newClosed,
    (checkBridge_iff oldMask newMask migration).mp bridged⟩

def togglePhase : Nat → Bool
  | 0 => false
  | generation + 1 => !togglePhase generation

def toggleCode (generation : Nat) : Nat :=
  if togglePhase generation then 43710 else 0

theorem toggle_next (generation : Nat) :
    toggleCode (generation + 1) =
      if togglePhase generation then 0 else 43710 := by
  cases phase : togglePhase generation <;> simp [toggleCode, togglePhase, phase]

theorem toggle_accepted (generation : Nat) :
    checkUpdate (table (toggleCode generation))
      (table (toggleCode (generation + 1)))
      (maskFromNat 15) (maskFromNat 15) (fun state => state) = true := by
  cases phase : togglePhase generation with
  | false =>
    have oldCode : toggleCode generation = 0 := by simp [toggleCode, phase]
    have newCode : toggleCode (generation + 1) = 43710 := by
      simp [toggle_next, phase]
    rw [oldCode, newCode]
    decide +kernel
  | true =>
    have oldCode : toggleCode generation = 43710 := by simp [toggleCode, phase]
    have newCode : toggleCode (generation + 1) = 0 := by
      simp [toggle_next, phase]
    rw [oldCode, newCode]
    decide +kernel

theorem zero_output (state input hidden : Bool) :
    ((table 0).step state input hidden).2 = false := by
  cases state <;> cases input <;> cases hidden <;> decide

theorem old_output (state input hidden : Bool) :
    ((table 43710).step state input hidden).2 = true := by
  cases state <;> cases input <;> cases hidden <;> decide

theorem toggle_changes_behavior (generation : Nat) (state input hidden : Bool) :
    ((table (toggleCode generation)).step state input hidden).2 ≠
      ((table (toggleCode (generation + 1))).step state input hidden).2 := by
  cases phase : togglePhase generation with
  | false =>
    have oldCode : toggleCode generation = 0 := by simp [toggleCode, phase]
    have newCode : toggleCode (generation + 1) = 43710 := by
      simp [toggle_next, phase]
    rw [oldCode, newCode, zero_output, old_output]
    decide
  | true =>
    have oldCode : toggleCode generation = 43710 := by simp [toggleCode, phase]
    have newCode : toggleCode (generation + 1) = 0 := by
      simp [toggle_next, phase]
    rw [oldCode, newCode, old_output, zero_output]
    decide

end Kafes.Finite
