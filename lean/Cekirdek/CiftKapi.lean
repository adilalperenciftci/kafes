import Cekirdek.Gecis

namespace Kafes.CiftKapi

def WireValid {State Public Incoming Secret Visible Outgoing : Type}
    (program : Program State (Public × Incoming) Secret (Visible × Outgoing))
    (states : State → State → Prop)
    (inRelation : Incoming → Incoming → Prop)
    (outRelation : Outgoing → Outgoing → Prop) : Prop :=
  ∀ left right, states left right →
    ∀ input incomingLeft incomingRight secretLeft secretRight,
      inRelation incomingLeft incomingRight →
      let leftResult := program.step left (input, incomingLeft) secretLeft
      let rightResult := program.step right (input, incomingRight) secretRight
      leftResult.2.1 = rightResult.2.1 ∧
        outRelation leftResult.2.2 rightResult.2.2 ∧
        states leftResult.1 rightResult.1

structure WireDescription (State Public Incoming Secret Visible Outgoing : Type) where
  program : Program State (Public × Incoming) Secret (Visible × Outgoing)
  relation : State → State → Prop

structure WirePayload (State Public Incoming Secret Visible Outgoing : Type) where
  target : WireDescription State Public Incoming Secret Visible Outgoing
  migrate : State → State

def WireBridge {State Public Incoming Secret Visible Outgoing : Type}
    (old : WireDescription State Public Incoming Secret Visible Outgoing)
    (payload : WirePayload State Public Incoming Secret Visible Outgoing) : Prop :=
  ∀ left right, old.relation left right →
    payload.target.relation (payload.migrate left) (payload.migrate right)

structure WireVerifier (State Public Incoming Secret Visible Outgoing : Type)
    (inRelation : Incoming → Incoming → Prop)
    (outRelation : Outgoing → Outgoing → Prop) where
  check : WireDescription State Public Incoming Secret Visible Outgoing →
    WirePayload State Public Incoming Secret Visible Outgoing → Bool
  sound : ∀ old payload, check old payload = true →
    WireValid payload.target.program payload.target.relation inRelation outRelation ∧
      WireBridge old payload

structure WireVersion (State Public Incoming Secret Visible Outgoing : Type)
    (inRelation : Incoming → Incoming → Prop)
    (outRelation : Outgoing → Outgoing → Prop) where
  description : WireDescription State Public Incoming Secret Visible Outgoing
  valid : WireValid description.program description.relation inRelation outRelation
  verifier : WireVerifier State Public Incoming Secret Visible Outgoing
    inRelation outRelation

def decision {State Public Incoming Secret Visible Outgoing : Type}
    {inRelation : Incoming → Incoming → Prop}
    {outRelation : Outgoing → Outgoing → Prop}
    (version : WireVersion State Public Incoming Secret Visible Outgoing
      inRelation outRelation)
    (payload : WirePayload State Public Incoming Secret Visible Outgoing) : Bool :=
  version.verifier.check version.description payload

def promote {State Public Incoming Secret Visible Outgoing : Type}
    {inRelation : Incoming → Incoming → Prop}
    {outRelation : Outgoing → Outgoing → Prop}
    (version : WireVersion State Public Incoming Secret Visible Outgoing
      inRelation outRelation)
    (payload : WirePayload State Public Incoming Secret Visible Outgoing) :
    WireVersion State Public Incoming Secret Visible Outgoing
      inRelation outRelation :=
  if accepted : decision version payload = true then
    { version with
      description := payload.target
      valid := (version.verifier.sound version.description payload accepted).1 }
  else version

def movedState {State Public Incoming Secret Visible Outgoing : Type}
    {inRelation : Incoming → Incoming → Prop}
    {outRelation : Outgoing → Outgoing → Prop}
    (version : WireVersion State Public Incoming Secret Visible Outgoing
      inRelation outRelation)
    (payload : WirePayload State Public Incoming Secret Visible Outgoing)
    (state : State) : State :=
  if decision version payload then payload.migrate state else state

theorem promote_related {State Public Incoming Secret Visible Outgoing : Type}
    {inRelation : Incoming → Incoming → Prop}
    {outRelation : Outgoing → Outgoing → Prop}
    (version : WireVersion State Public Incoming Secret Visible Outgoing
      inRelation outRelation)
    (payload : WirePayload State Public Incoming Secret Visible Outgoing)
    (left right : State) (related : version.description.relation left right) :
    (promote version payload).description.relation
      (movedState version payload left) (movedState version payload right) := by
  by_cases accepted : decision version payload = true
  · have bridge := (version.verifier.sound version.description payload accepted).2
    simpa [promote, movedState, accepted] using bridge left right related
  · simpa [promote, movedState, accepted] using related

structure Config (A B P HL HR OL OR WLR WRL : Type)
    (qLR : WLR → WLR → Prop) (qRL : WRL → WRL → Prop) where
  left : WireVersion A P WRL HL OL WLR qRL qLR
  right : WireVersion B P WLR HR OR WRL qLR qRL

structure Runtime (A B WLR WRL : Type) where
  leftState : A
  rightState : B
  wireLR : WLR
  wireRL : WRL

def wiredProgram {A B P HL HR OL OR WLR WRL : Type}
    (left : Program A (P × WRL) HL (OL × WLR))
    (right : Program B (P × WLR) HR (OR × WRL)) :
    Program (Runtime A B WLR WRL) P (HL × HR) (OL × OR) :=
  { step := fun runtime input hidden =>
      let leftResult := left.step runtime.leftState (input, runtime.wireRL) hidden.1
      let rightResult := right.step runtime.rightState (input, runtime.wireLR) hidden.2
      ({ leftState := leftResult.1, rightState := rightResult.1,
         wireLR := leftResult.2.2, wireRL := rightResult.2.2 },
        (leftResult.2.1, rightResult.2.1)) }

inductive Action (A B P HL HR OL OR WLR WRL : Type) where
  | updateLeft : WirePayload A P WRL HL OL WLR → Action A B P HL HR OL OR WLR WRL
  | updateRight : WirePayload B P WLR HR OR WRL → Action A B P HL HR OL OR WLR WRL
  | tick : P → Action A B P HL HR OL OR WLR WRL

inductive Reply (OL OR : Type) where
  | leftDecision : Bool → Reply OL OR
  | rightDecision : Bool → Reply OL OR
  | output : OL → OR → Reply OL OR

variable {A B P HL HR OL OR WLR WRL : Type}
variable {qLR : WLR → WLR → Prop} {qRL : WRL → WRL → Prop}

def Related (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (left right : Runtime A B WLR WRL) : Prop :=
  config.left.description.relation left.leftState right.leftState ∧
    config.right.description.relation left.rightState right.rightState ∧
    qLR left.wireLR right.wireLR ∧ qRL left.wireRL right.wireRL

def jointProgram (config : Config A B P HL HR OL OR WLR WRL qLR qRL) :
    Program (Runtime A B WLR WRL) P (HL × HR) (OL × OR) :=
  wiredProgram config.left.description.program config.right.description.program

def nextConfig (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (action : Action A B P HL HR OL OR WLR WRL) :
    Config A B P HL HR OL OR WLR WRL qLR qRL :=
  match action with
  | .updateLeft payload => { config with left := promote config.left payload }
  | .updateRight payload => { config with right := promote config.right payload }
  | .tick _ => config

def advance (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (runtime : Runtime A B WLR WRL)
    (action : Action A B P HL HR OL OR WLR WRL)
    (hidden : HL × HR) : Runtime A B WLR WRL × Reply OL OR :=
  match action with
  | .updateLeft payload =>
    ({ runtime with leftState := movedState config.left payload runtime.leftState },
      .leftDecision (decision config.left payload))
  | .updateRight payload =>
    ({ runtime with rightState := movedState config.right payload runtime.rightState },
      .rightDecision (decision config.right payload))
  | .tick input =>
    let leftResult := config.left.description.program.step
      runtime.leftState (input, runtime.wireRL) hidden.1
    let rightResult := config.right.description.program.step
      runtime.rightState (input, runtime.wireLR) hidden.2
    ({ leftState := leftResult.1, rightState := rightResult.1,
       wireLR := leftResult.2.2, wireRL := rightResult.2.2 },
      .output leftResult.2.1 rightResult.2.1)

theorem advance_related
    (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (left right : Runtime A B WLR WRL)
    (action : Action A B P HL HR OL OR WLR WRL)
    (hiddenLeft hiddenRight : HL × HR)
    (related : Related config left right) :
    (advance config left action hiddenLeft).2 =
        (advance config right action hiddenRight).2 ∧
      Related (nextConfig config action)
        (advance config left action hiddenLeft).1
        (advance config right action hiddenRight).1 := by
  rcases related with ⟨leftRelated, rightRelated, wireLR, wireRL⟩
  cases action with
  | updateLeft payload =>
    dsimp [advance, nextConfig, Related]
    exact ⟨rfl, promote_related config.left payload _ _ leftRelated,
      rightRelated, wireLR, wireRL⟩
  | updateRight payload =>
    dsimp [advance, nextConfig, Related]
    exact ⟨rfl, leftRelated,
      promote_related config.right payload _ _ rightRelated, wireLR, wireRL⟩
  | tick input =>
    have leftStep := config.left.valid left.leftState right.leftState
      leftRelated input left.wireRL right.wireRL
      hiddenLeft.1 hiddenRight.1 wireRL
    have rightStep := config.right.valid left.rightState right.rightState
      rightRelated input left.wireLR right.wireLR
      hiddenLeft.2 hiddenRight.2 wireLR
    dsimp [advance, nextConfig, Related]
    constructor
    · rw [leftStep.1, rightStep.1]
    · exact ⟨leftStep.2.2, rightStep.2.2,
        leftStep.2.1, rightStep.2.1⟩

theorem joint_valid (config : Config A B P HL HR OL OR WLR WRL qLR qRL) :
    Valid (jointProgram config) (Related config) := by
  intro left right related input hiddenLeft hiddenRight
  rcases related with ⟨leftRelated, rightRelated, wireLR, wireRL⟩
  have leftStep := config.left.valid left.leftState right.leftState
    leftRelated input left.wireRL right.wireRL
    hiddenLeft.1 hiddenRight.1 wireRL
  have rightStep := config.right.valid left.rightState right.rightState
    rightRelated input left.wireLR right.wireLR
    hiddenLeft.2 hiddenRight.2 wireLR
  dsimp [jointProgram, wiredProgram, Related]
  exact ⟨Prod.ext leftStep.1 rightStep.1,
    leftStep.2.2, rightStep.2.2, leftStep.2.1, rightStep.2.1⟩

def leftMigration (migration : A → A) (runtime : Runtime A B WLR WRL) :
    Runtime A B WLR WRL :=
  { runtime with leftState := migration runtime.leftState }

def rightMigration (migration : B → B) (runtime : Runtime A B WLR WRL) :
    Runtime A B WLR WRL :=
  { runtime with rightState := migration runtime.rightState }

theorem frozen_left_exact (old : Runtime A B WLR WRL → Runtime A B WLR WRL → Prop)
    (newLeft : Program A (P × WRL) HL (OL × WLR))
    (right : Program B (P × WLR) HR (OR × WRL)) (migration : A → A) :
    (∀ left rightRuntime, old left rightRuntime →
      ObservationallyEqual (wiredProgram newLeft right)
        (leftMigration migration left) (leftMigration migration rightRuntime)) ↔
      ∃ relation : Runtime A B WLR WRL → Runtime A B WLR WRL → Prop,
        Valid (wiredProgram newLeft right) relation ∧
          ∀ left rightRuntime, old left rightRuntime →
            relation (leftMigration migration left)
              (leftMigration migration rightRuntime) := by
  exact transition_safe_iff_certificate old
    (wiredProgram newLeft right) (leftMigration migration)

theorem frozen_right_exact (old : Runtime A B WLR WRL → Runtime A B WLR WRL → Prop)
    (left : Program A (P × WRL) HL (OL × WLR))
    (newRight : Program B (P × WLR) HR (OR × WRL)) (migration : B → B) :
    (∀ leftRuntime rightRuntime, old leftRuntime rightRuntime →
      ObservationallyEqual (wiredProgram left newRight)
        (rightMigration migration leftRuntime)
        (rightMigration migration rightRuntime)) ↔
      ∃ relation : Runtime A B WLR WRL → Runtime A B WLR WRL → Prop,
        Valid (wiredProgram left newRight) relation ∧
          ∀ leftRuntime rightRuntime, old leftRuntime rightRuntime →
            relation (rightMigration migration leftRuntime)
              (rightMigration migration rightRuntime) := by
  exact transition_safe_iff_certificate old
    (wiredProgram left newRight) (rightMigration migration)

theorem accepted_left_frozen_safe
    (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (payload : WirePayload A P WRL HL OL WLR)
    (accepted : decision config.left payload = true) :
    TransitionSafe (Related config)
      (jointProgram (nextConfig config (.updateLeft payload)))
      (leftMigration payload.migrate) := by
  apply (transition_safe_iff_certificate _ _ _).2
  refine ⟨Related (nextConfig config (.updateLeft payload)), joint_valid _, ?_⟩
  intro left right related
  rcases related with ⟨leftRelated, rightRelated, wireLR, wireRL⟩
  have migrated := promote_related config.left payload
    left.leftState right.leftState leftRelated
  have nextLeft : (promote config.left payload).description.relation
      (payload.migrate left.leftState) (payload.migrate right.leftState) := by
    simpa [movedState, accepted] using migrated
  exact ⟨nextLeft, rightRelated, wireLR, wireRL⟩

theorem accepted_right_frozen_safe
    (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (payload : WirePayload B P WLR HR OR WRL)
    (accepted : decision config.right payload = true) :
    TransitionSafe (Related config)
      (jointProgram (nextConfig config (.updateRight payload)))
      (rightMigration payload.migrate) := by
  apply (transition_safe_iff_certificate _ _ _).2
  refine ⟨Related (nextConfig config (.updateRight payload)), joint_valid _, ?_⟩
  intro left right related
  rcases related with ⟨leftRelated, rightRelated, wireLR, wireRL⟩
  have migrated := promote_related config.right payload
    left.rightState right.rightState rightRelated
  have nextRight : (promote config.right payload).description.relation
      (payload.migrate left.rightState) (payload.migrate right.rightState) := by
    simpa [movedState, accepted] using migrated
  exact ⟨leftRelated, nextRight, wireLR, wireRL⟩

theorem rejected_left_unchanged
    (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (runtime : Runtime A B WLR WRL)
    (payload : WirePayload A P WRL HL OL WLR) (hidden : HL × HR)
    (rejected : decision config.left payload = false) :
    nextConfig config (.updateLeft payload) = config ∧
      (advance config runtime (.updateLeft payload) hidden).1 = runtime ∧
      (advance config runtime (.updateLeft payload) hidden).2 =
        .leftDecision false := by
  simp [nextConfig, advance, promote, movedState, rejected]

theorem rejected_right_unchanged
    (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (runtime : Runtime A B WLR WRL)
    (payload : WirePayload B P WLR HR OR WRL) (hidden : HL × HR)
    (rejected : decision config.right payload = false) :
    nextConfig config (.updateRight payload) = config ∧
      (advance config runtime (.updateRight payload) hidden).1 = runtime ∧
      (advance config runtime (.updateRight payload) hidden).2 =
        .rightDecision false := by
  simp [nextConfig, advance, promote, movedState, rejected]

def run (steps : Nat)
    (strategy : List (Reply OL OR) → Action A B P HL HR OL OR WLR WRL)
    (hidden : Nat → HL × HR)
    (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (runtime : Runtime A B WLR WRL)
    (history : List (Reply OL OR)) (offset : Nat) : List (Reply OL OR) :=
  match steps with
  | 0 => history
  | next + 1 =>
    let action := strategy history
    let result := advance config runtime action (hidden offset)
    run next strategy hidden (nextConfig config action) result.1
      (history ++ [result.2]) (offset + 1)

theorem run_related (steps : Nat)
    (strategy : List (Reply OL OR) → Action A B P HL HR OL OR WLR WRL)
    (hiddenLeft hiddenRight : Nat → HL × HR)
    (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (left right : Runtime A B WLR WRL)
    (history : List (Reply OL OR)) (offset : Nat)
    (related : Related config left right) :
    run steps strategy hiddenLeft config left history offset =
      run steps strategy hiddenRight config right history offset := by
  induction steps generalizing config left right history offset with
  | zero => rfl
  | succ next inductionHypothesis =>
    let action := strategy history
    let next := nextConfig config action
    let leftResult := advance config left action (hiddenLeft offset)
    let rightResult := advance config right action (hiddenRight offset)
    have oneStep := advance_related config left right action
      (hiddenLeft offset) (hiddenRight offset) related
    have sameReply : leftResult.2 = rightResult.2 := oneStep.1
    have nextRelated : Related next leftResult.1 rightResult.1 := oneStep.2
    change run _ strategy hiddenLeft next leftResult.1
        (history ++ [leftResult.2]) (offset + 1) =
      run _ strategy hiddenRight next rightResult.1
        (history ++ [rightResult.2]) (offset + 1)
    rw [sameReply]
    exact inductionHypothesis next leftResult.1 rightResult.1
      (history ++ [rightResult.2]) (offset + 1) nextRelated

theorem arbitrary_D1_safe (steps : Nat)
    (strategy : List (Reply OL OR) → Action A B P HL HR OL OR WLR WRL)
    (hiddenLeft hiddenRight : Nat → HL × HR)
    (config : Config A B P HL HR OL OR WLR WRL qLR qRL)
    (initial : Runtime A B WLR WRL)
    (initialRelated : Related config initial initial) :
    run steps strategy hiddenLeft config initial [] 0 =
      run steps strategy hiddenRight config initial [] 0 :=
  run_related steps strategy hiddenLeft hiddenRight config initial initial
    [] 0 initialRelated

def visibleOnly {State Public Incoming Secret Visible Outgoing : Type}
    (program : Program State (Public × Incoming) Secret (Visible × Outgoing)) :
    Program State (Public × Incoming) Secret Visible :=
  { step := fun state input hidden =>
      let result := program.step state input hidden
      (result.1, result.2.1) }

def counterLeftBefore : Program Unit (Unit × Bool) Bool (Bool × Bool) :=
  { step := fun _ input _ => ((), (input.2, false)) }

def counterLeftAfter : Program Unit (Unit × Bool) Bool (Bool × Bool) :=
  { step := fun _ input hidden => ((), (input.2, hidden)) }

def counterRight : Program Unit (Unit × Bool) Bool (Bool × Bool) :=
  { step := fun _ input _ => ((), (input.2, input.2)) }

theorem counter_each_gate_locally_safe :
    Valid (visibleOnly counterLeftBefore) (fun _ _ : Unit => True) ∧
      Valid (visibleOnly counterLeftAfter) (fun _ _ : Unit => True) ∧
      Valid (visibleOnly counterRight) (fun _ _ : Unit => True) := by
  constructor
  · intro left right _ input secretLeft secretRight
    exact ⟨rfl, trivial⟩
  constructor
  · intro left right _ input secretLeft secretRight
    exact ⟨rfl, trivial⟩
  · intro left right _ input secretLeft secretRight
    exact ⟨rfl, trivial⟩

theorem counter_state_bridge :
    ∀ _left _right : Unit, True → True := by
  intro _left _right _
  trivial

def counterInitial : Runtime Unit Unit Bool Bool :=
  { leftState := (), rightState := (), wireLR := false, wireRL := false }

def counterInputs (firstSecret : Bool) : List (Unit × (Bool × Bool)) :=
  [((), (firstSecret, false)), ((), (false, false))]

theorem counter_original_valid :
    Valid (wiredProgram counterLeftBefore counterRight) Eq := by
  intro left right related input hiddenLeft hiddenRight
  cases related
  exact ⟨rfl, rfl⟩

theorem counter_original_safe :
    ObservationallyEqual (wiredProgram counterLeftBefore counterRight)
      counterInitial counterInitial :=
  valid_observationally_equal _ Eq counter_original_valid _ _ rfl

theorem counter_leak_traces :
    outputs (wiredProgram counterLeftAfter counterRight) counterInitial
        (counterInputs false) = [(false, false), (false, false)] ∧
      outputs (wiredProgram counterLeftAfter counterRight) counterInitial
        (counterInputs true) = [(false, false), (false, true)] := by
  decide

theorem counter_after_update_leaks :
    outputs (wiredProgram counterLeftAfter counterRight) counterInitial
        (counterInputs false) ≠
      outputs (wiredProgram counterLeftAfter counterRight) counterInitial
        (counterInputs true) := by
  rw [counter_leak_traces.1, counter_leak_traces.2]
  decide

theorem counter_no_compatible_wire_certificate
    (qLR qRL : Bool → Bool → Prop)
    (leftStates rightStates : Unit → Unit → Prop)
    (leftInitial : leftStates () ()) (rightInitial : rightStates () ())
    (initialWireRL : qRL false false)
    (leftValid : WireValid counterLeftAfter leftStates qRL qLR)
    (rightValid : WireValid counterRight rightStates qLR qRL) : False := by
  have crossed : qLR false true :=
    (leftValid () () leftInitial () false false false true initialWireRL).2.1
  have contradiction : false = true :=
    (rightValid () () rightInitial () false true false false crossed).1
  cases contradiction

def firstBitRelated (left right : Bool × Bool) : Prop := left.1 = right.1

def coupledLeftBefore :
    Program Unit (Bool × (Bool × Bool)) Bool (Bool × (Bool × Bool)) :=
  { step := fun _ input hidden => ((), (input.2.1, (input.1, hidden))) }

def coupledLeftAfter :
    Program Unit (Bool × (Bool × Bool)) Bool (Bool × (Bool × Bool)) :=
  { step := fun _ input hidden => ((), (!input.2.1, (input.1, hidden))) }

def coupledRightBefore :
    Program Unit (Bool × (Bool × Bool)) Bool (Bool × (Bool × Bool)) :=
  { step := fun _ input hidden => ((), (input.2.1, (input.1, hidden))) }

def coupledRightAfter :
    Program Unit (Bool × (Bool × Bool)) Bool (Bool × (Bool × Bool)) :=
  { step := fun _ input hidden => ((), (!input.2.1, (input.1, hidden))) }

theorem coupled_left_before_valid :
    WireValid coupledLeftBefore (fun _ _ : Unit => True)
      firstBitRelated firstBitRelated := by
  intro left right _ input incomingLeft incomingRight secretLeft secretRight related
  exact ⟨related, rfl, trivial⟩

theorem coupled_left_after_valid :
    WireValid coupledLeftAfter (fun _ _ : Unit => True)
      firstBitRelated firstBitRelated := by
  intro left right _ input incomingLeft incomingRight secretLeft secretRight related
  exact ⟨congrArg Bool.not related, rfl, trivial⟩

theorem coupled_right_before_valid :
    WireValid coupledRightBefore (fun _ _ : Unit => True)
      firstBitRelated firstBitRelated := by
  intro left right _ input incomingLeft incomingRight secretLeft secretRight related
  exact ⟨related, rfl, trivial⟩

theorem coupled_right_after_valid :
    WireValid coupledRightAfter (fun _ _ : Unit => True)
      firstBitRelated firstBitRelated := by
  intro left right _ input incomingLeft incomingRight secretLeft secretRight related
  exact ⟨congrArg Bool.not related, rfl, trivial⟩

noncomputable def semanticVerifier
    {State Public Incoming Secret Visible Outgoing : Type}
    (inRelation : Incoming → Incoming → Prop)
    (outRelation : Outgoing → Outgoing → Prop) :
    WireVerifier State Public Incoming Secret Visible Outgoing
      inRelation outRelation := by
  classical
  exact {
    check := fun old payload =>
      decide (WireValid payload.target.program payload.target.relation
        inRelation outRelation ∧ WireBridge old payload)
    sound := by
      intro old payload accepted
      exact of_decide_eq_true accepted }

theorem semanticVerifier_complete
    {State Public Incoming Secret Visible Outgoing : Type}
    (inRelation : Incoming → Incoming → Prop)
    (outRelation : Outgoing → Outgoing → Prop)
    (old : WireDescription State Public Incoming Secret Visible Outgoing)
    (payload : WirePayload State Public Incoming Secret Visible Outgoing)
    (evidence : WireValid payload.target.program payload.target.relation
      inRelation outRelation ∧ WireBridge old payload) :
    (semanticVerifier inRelation outRelation).check old payload = true := by
  classical
  simpa [semanticVerifier] using evidence

theorem semanticVerifier_rejects
    {State Public Incoming Secret Visible Outgoing : Type}
    (inRelation : Incoming → Incoming → Prop)
    (outRelation : Outgoing → Outgoing → Prop)
    (old : WireDescription State Public Incoming Secret Visible Outgoing)
    (payload : WirePayload State Public Incoming Secret Visible Outgoing)
    (invalid : ¬ (WireValid payload.target.program payload.target.relation
      inRelation outRelation ∧ WireBridge old payload)) :
    (semanticVerifier inRelation outRelation).check old payload = false := by
  classical
  simpa [semanticVerifier] using decide_eq_false invalid

noncomputable def coupledConfig :
    Config Unit Unit Bool Bool Bool Bool Bool (Bool × Bool) (Bool × Bool)
      firstBitRelated firstBitRelated :=
  { left := {
      description := { program := coupledLeftBefore, relation := fun _ _ => True }
      valid := coupled_left_before_valid
      verifier := semanticVerifier firstBitRelated firstBitRelated }
    right := {
      description := { program := coupledRightBefore, relation := fun _ _ => True }
      valid := coupled_right_before_valid
      verifier := semanticVerifier firstBitRelated firstBitRelated } }

def coupledLeftUpdate : WirePayload Unit Bool (Bool × Bool) Bool Bool (Bool × Bool) :=
  { target := { program := coupledLeftAfter, relation := fun _ _ => True }
    migrate := id }

def coupledRightUpdate : WirePayload Unit Bool (Bool × Bool) Bool Bool (Bool × Bool) :=
  { target := { program := coupledRightAfter, relation := fun _ _ => True }
    migrate := id }

def coupledBadLeft :
    Program Unit (Bool × (Bool × Bool)) Bool (Bool × (Bool × Bool)) :=
  { step := fun _ input hidden => ((), (input.2.1, (hidden, false))) }

def coupledBadUpdate : WirePayload Unit Bool (Bool × Bool) Bool Bool (Bool × Bool) :=
  { target := { program := coupledBadLeft, relation := fun _ _ => True }
    migrate := id }

def coupledStart : Runtime Unit Unit (Bool × Bool) (Bool × Bool) :=
  { leftState := (), rightState := (),
    wireLR := (false, false), wireRL := (false, true) }

theorem coupled_left_accepted :
    decision coupledConfig.left coupledLeftUpdate = true := by
  apply semanticVerifier_complete firstBitRelated firstBitRelated
  exact ⟨coupled_left_after_valid, by
    intro left right related
    trivial⟩

theorem coupled_right_accepted_after_left :
    decision (nextConfig coupledConfig (.updateLeft coupledLeftUpdate)).right
      coupledRightUpdate = true := by
  apply semanticVerifier_complete firstBitRelated firstBitRelated
  exact ⟨coupled_right_after_valid, by
    intro left right related
    trivial⟩

theorem coupled_bad_update_rejected :
    decision coupledConfig.left coupledBadUpdate = false := by
  apply semanticVerifier_rejects firstBitRelated firstBitRelated
  intro evidence
  have different : false = true :=
    (evidence.1 () () trivial false (false, false) (false, false)
      false true rfl).2.1
  cases different

theorem coupled_rejection_preserves_everything
    (runtime : Runtime Unit Unit (Bool × Bool) (Bool × Bool))
    (hidden : Bool × Bool) :
    nextConfig coupledConfig (.updateLeft coupledBadUpdate) = coupledConfig ∧
      (advance coupledConfig runtime (.updateLeft coupledBadUpdate) hidden).1 = runtime ∧
      (advance coupledConfig runtime (.updateLeft coupledBadUpdate) hidden).2 =
        .leftDecision false :=
  rejected_left_unchanged coupledConfig runtime coupledBadUpdate hidden
    coupled_bad_update_rejected

theorem coupled_left_update_installed :
    (nextConfig coupledConfig (.updateLeft coupledLeftUpdate)).left.description.program =
      coupledLeftAfter := by
  change (promote coupledConfig.left coupledLeftUpdate).description.program = _
  simp [promote, coupled_left_accepted]
  rfl

theorem coupled_right_update_installed :
    (nextConfig (nextConfig coupledConfig (.updateLeft coupledLeftUpdate))
      (.updateRight coupledRightUpdate)).right.description.program =
      coupledRightAfter := by
  have accepted : decision coupledConfig.right coupledRightUpdate = true :=
    coupled_right_accepted_after_left
  change (promote coupledConfig.right coupledRightUpdate).description.program = _
  simp [promote, accepted]
  rfl

theorem coupled_start_related : Related coupledConfig coupledStart coupledStart := by
  exact ⟨trivial, trivial, rfl, rfl⟩

theorem coupled_secret_wires_really_differ :
    let network := wiredProgram coupledLeftAfter coupledRightBefore
    let first := (network.step coupledStart true (false, false)).1
    let second := (network.step coupledStart true (true, true)).1
    first.wireLR ≠ second.wireLR ∧ firstBitRelated first.wireLR second.wireLR ∧
      first.wireRL ≠ second.wireRL ∧ firstBitRelated first.wireRL second.wireRL := by
  simp [wiredProgram, coupledLeftAfter, coupledRightBefore,
    coupledStart, firstBitRelated]

theorem coupled_updates_change_visible_outputs :
    (coupledLeftBefore.step () (false, (false, false)) false).2.1 ≠
      (coupledLeftAfter.step () (false, (false, false)) false).2.1 ∧
    (coupledRightBefore.step () (false, (false, false)) false).2.1 ≠
      (coupledRightAfter.step () (false, (false, false)) false).2.1 := by
  decide

theorem coupled_arbitrary_D1_safe (steps : Nat)
    (strategy : List (Reply Bool Bool) →
      Action Unit Unit Bool Bool Bool Bool Bool (Bool × Bool) (Bool × Bool))
    (hiddenLeft hiddenRight : Nat → Bool × Bool) :
    run steps strategy hiddenLeft coupledConfig coupledStart [] 0 =
      run steps strategy hiddenRight coupledConfig coupledStart [] 0 :=
  arbitrary_D1_safe steps strategy hiddenLeft hiddenRight
    coupledConfig coupledStart coupled_start_related

def coupledStrategy (history : List (Reply Bool Bool)) :
    Action Unit Unit Bool Bool Bool Bool Bool (Bool × Bool) (Bool × Bool) :=
  match history.length with
  | 0 => .updateLeft coupledLeftUpdate
  | 1 => .tick true
  | 2 => .updateRight coupledRightUpdate
  | _ => .tick false

theorem coupled_asynchronous_strategy_safe (steps : Nat)
    (hiddenLeft hiddenRight : Nat → Bool × Bool) :
    run steps coupledStrategy hiddenLeft coupledConfig coupledStart [] 0 =
      run steps coupledStrategy hiddenRight coupledConfig coupledStart [] 0 :=
  coupled_arbitrary_D1_safe steps coupledStrategy hiddenLeft hiddenRight

theorem coupled_first_advance (hidden : Bool × Bool) :
    advance coupledConfig coupledStart (.updateLeft coupledLeftUpdate) hidden =
      (coupledStart, .leftDecision true) := by
  simp [advance, movedState, coupled_left_accepted]

theorem coupled_second_reply (hidden : Bool × Bool) :
    (advance (nextConfig coupledConfig (.updateLeft coupledLeftUpdate))
      coupledStart (.tick true) hidden).2 = .output true false := by
  simp only [advance, coupled_left_update_installed]
  rfl

theorem coupled_third_reply
    (runtime : Runtime Unit Unit (Bool × Bool) (Bool × Bool))
    (hidden : Bool × Bool) :
    (advance (nextConfig coupledConfig (.updateLeft coupledLeftUpdate))
      runtime (.updateRight coupledRightUpdate) hidden).2 =
        .rightDecision true := by
  simp [advance, coupled_right_accepted_after_left]

theorem coupled_three_actions_history (hidden : Nat → Bool × Bool) :
    run 3 coupledStrategy hidden coupledConfig coupledStart [] 0 =
      [Reply.leftDecision true, Reply.output true false,
        Reply.rightDecision true] := by
  simp [run, coupledStrategy, coupled_first_advance, coupled_second_reply]
  exact coupled_third_reply _ _

end Kafes.CiftKapi

#print axioms Kafes.CiftKapi.joint_valid
#print axioms Kafes.CiftKapi.frozen_left_exact
#print axioms Kafes.CiftKapi.frozen_right_exact
#print axioms Kafes.CiftKapi.accepted_left_frozen_safe
#print axioms Kafes.CiftKapi.accepted_right_frozen_safe
#print axioms Kafes.CiftKapi.advance_related
#print axioms Kafes.CiftKapi.rejected_left_unchanged
#print axioms Kafes.CiftKapi.rejected_right_unchanged
#print axioms Kafes.CiftKapi.run_related
#print axioms Kafes.CiftKapi.arbitrary_D1_safe
#print axioms Kafes.CiftKapi.counter_original_safe
#print axioms Kafes.CiftKapi.counter_after_update_leaks
#print axioms Kafes.CiftKapi.counter_no_compatible_wire_certificate
#print axioms Kafes.CiftKapi.coupled_left_accepted
#print axioms Kafes.CiftKapi.coupled_right_accepted_after_left
#print axioms Kafes.CiftKapi.coupled_bad_update_rejected
#print axioms Kafes.CiftKapi.coupled_arbitrary_D1_safe
#print axioms Kafes.CiftKapi.coupled_asynchronous_strategy_safe
#print axioms Kafes.CiftKapi.coupled_three_actions_history
