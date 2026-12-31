import Cekirdek.EnGevsek
import Cekirdek.YanSonuclar
import Cekirdek.Gecis

namespace Kafes.ModelBirlik

universe u v w

def machineProgram {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : YanSonuclar.Machine Open Hidden Visible) :
    Program machine.State Open Hidden Visible :=
  ⟨machine.step⟩

theorem machine_safe_iff_core {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (machine : YanSonuclar.Machine Open Hidden Visible) :
    YanSonuclar.Safe machine ↔ Valid (machineProgram machine) machine.rel := by
  constructor
  · intro safe left right paired input hiddenLeft hiddenRight
    exact safe left right input hiddenLeft hiddenRight paired
  · intro valid left right input hiddenLeft hiddenRight paired
    exact valid left right paired input hiddenLeft hiddenRight

theorem candidate_valid_iff_core {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (machine : YanSonuclar.Machine Open Hidden Visible)
    (candidate : YanSonuclar.Candidate machine) :
    YanSonuclar.Valid machine candidate ↔
      Valid (machineProgram candidate.next) candidate.next.rel ∧
        ∀ left right, machine.rel left right →
          candidate.next.rel (candidate.migrate left) (candidate.migrate right) := by
  constructor
  · intro valid
    exact ⟨(machine_safe_iff_core candidate.next).mp valid.1, valid.2⟩
  · intro valid
    exact ⟨(machine_safe_iff_core candidate.next).mpr valid.1, valid.2⟩

def toyProgram (rule : S1.Rule) : Program S1.History S1.Action Bool S1.Event where
  step := fun history action hidden =>
    let event := S1.nextEvent rule history hidden action
    (event :: history, event)

def toyRelation (rule : S1.Rule) (left right : S1.History) : Prop :=
  left = right ∧ S1.Reachable rule left

theorem toy_next_event_secret_free (rule : S1.Rule) (localSafe : S1.Local rule)
    (history : S1.History) (reachable : S1.Reachable rule history)
    (action : S1.Action) (hiddenLeft hiddenRight : Bool) :
    S1.nextEvent rule history hiddenLeft action =
      S1.nextEvent rule history hiddenRight action := by
  cases action with
  | arm => simp [S1.nextEvent]
  | probe =>
    cases armed : S1.armed history with
    | false => simp [S1.nextEvent, armed]
    | true =>
      have denied := localSafe history reachable armed
      simp [S1.nextEvent, armed, denied]

theorem toyRelation_valid (rule : S1.Rule) (localSafe : S1.Local rule) :
    Valid (toyProgram rule) (toyRelation rule) := by
  intro left right related action hiddenLeft hiddenRight
  rcases related with ⟨rfl, reachable⟩
  have equalEvent := toy_next_event_secret_free rule localSafe left reachable
    action hiddenLeft hiddenRight
  have equalFalse := toy_next_event_secret_free rule localSafe left reachable
    action hiddenLeft false
  have nextReachable : S1.Reachable rule
      (S1.nextEvent rule left false action :: left) :=
    (S1.reachable_cons_iff rule _ left).2 ⟨reachable, rfl⟩
  have nextRelated : toyRelation rule
      (S1.nextEvent rule left hiddenLeft action :: left)
      (S1.nextEvent rule left hiddenRight action :: left) :=
    ⟨congrArg (fun event => event :: left) equalEvent,
      by simpa [toyRelation, equalFalse] using nextReachable⟩
  exact ⟨by simpa [toyProgram] using equalEvent,
    by simpa [toyProgram] using nextRelated⟩

theorem toy_observationally_equal_safe (rule : S1.Rule)
    (observations : ObservationallyEqual (toyProgram rule) [] []) :
    S1.Safe rule := by
  intro strategy rounds
  have valid := observationally_equal_valid (toyProgram rule)
  have prefixProperty : ∀ count,
      S1.run rule strategy false count = S1.run rule strategy true count ∧
        ObservationallyEqual (toyProgram rule)
          (S1.run rule strategy false count) (S1.run rule strategy true count) := by
    intro count
    induction count with
    | zero => exact ⟨rfl, observations⟩
    | succ count previous =>
      obtain ⟨sameHistory, stillEqual⟩ := previous
      let history := S1.run rule strategy false count
      have paired : ObservationallyEqual (toyProgram rule) history history := by
        simpa [history, sameHistory] using stillEqual
      have step := valid history history paired (strategy count history) false true
      have sameEvent : S1.nextEvent rule history false (strategy count history) =
          S1.nextEvent rule history true (strategy count history) := by
        simpa [toyProgram] using step.1
      constructor
      · simp only [S1.run]
        rw [← sameHistory]
        exact congrArg (fun event => event :: history) sameEvent
      · simp only [S1.run]
        rw [← sameHistory]
        simpa [toyProgram, history] using step.2
  exact (prefixProperty rounds).1

theorem toy_stream_safe_iff_core (rule : S1.Rule) :
    S1.StreamSafe rule ↔ ObservationallyEqual (toyProgram rule) [] [] := by
  constructor
  · intro safe
    have localSafe := (S1.stream_safe_iff_local rule).mp safe
    have initial : toyRelation rule [] [] :=
      ⟨rfl, ⟨fun _ _ => .arm, 0, rfl⟩⟩
    exact valid_observationally_equal (toyProgram rule) (toyRelation rule)
      (toyRelation_valid rule localSafe) [] [] initial
  · intro observations
    exact (S1.safe_iff_stream_safe rule).mp
      (toy_observationally_equal_safe rule observations)

theorem toy_safe_iff_core (rule : S1.Rule) :
    S1.Safe rule ↔ ObservationallyEqual (toyProgram rule) [] [] :=
  (S1.safe_iff_stream_safe rule).trans (toy_stream_safe_iff_core rule)

abbrev ExecutionStrategy (Open : Type u) (Hidden : Type v) (Visible : Type w) :=
  (system : YanSonuclar.Public Open Hidden Visible) →
    List (YanSonuclar.Event Visible) → YanSonuclar.Action system.machine

def actionReply {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (execution : YanSonuclar.Execution Open Hidden Visible)
    (action : YanSonuclar.Action execution.system.machine) (hidden : Hidden) :
    YanSonuclar.Event Visible :=
  match action with
  | .program input => .output (execution.system.machine.step execution.state input hidden).2
  | .update candidate _ _ =>
    if execution.system.checker execution.system.machine candidate then
      .accepted
    else .rejected

def executionProgram {Open : Type u} {Hidden : Type v} {Visible : Type w} :
    Program (YanSonuclar.Execution Open Hidden Visible)
      (ExecutionStrategy Open Hidden Visible) Hidden (YanSonuclar.Event Visible) where
  step := fun execution strategy hidden =>
    let action := strategy execution.system execution.trace
    (YanSonuclar.oneTurn execution action hidden, actionReply execution action hidden)

def executionRelated {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (left right : YanSonuclar.Execution Open Hidden Visible) : Prop :=
  ∃ (system : YanSonuclar.Public Open Hidden Visible)
      (leftState rightState : system.machine.State)
      (trace : List (YanSonuclar.Event Visible)),
    left = ⟨system, leftState, trace⟩ ∧
      right = ⟨system, rightState, trace⟩ ∧
      system.machine.rel leftState rightState

theorem executionProgram_valid {Open : Type u} {Hidden : Type v}
    {Visible : Type w} :
    Valid (executionProgram (Open := Open) (Hidden := Hidden) (Visible := Visible))
      executionRelated := by
  intro left right paired strategy hiddenLeft hiddenRight
  obtain ⟨system, leftState, rightState, trace, rfl, rfl, related⟩ := paired
  let action := strategy system trace
  have sameReply : actionReply ⟨system, leftState, trace⟩ action hiddenLeft =
      actionReply ⟨system, rightState, trace⟩ action hiddenRight := by
    cases action with
    | program input =>
      exact congrArg YanSonuclar.Event.output
        (system.isSafe leftState rightState input hiddenLeft hiddenRight related).1
    | update candidate replacement proof => rfl
  obtain ⟨next, newLeft, newRight, event, leftTurn, rightTurn, nextRelated⟩ :=
    YanSonuclar.oneTurn_related system leftState rightState trace related action
      hiddenLeft hiddenRight
  refine ⟨sameReply, ⟨next, newLeft, newRight, trace ++ [event], ?_, ?_, nextRelated⟩⟩
  · exact leftTurn
  · exact rightTurn

theorem actionReply_appended {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (execution : YanSonuclar.Execution Open Hidden Visible)
    (action : YanSonuclar.Action execution.system.machine) (hidden : Hidden) :
    (YanSonuclar.oneTurn execution action hidden).trace =
      execution.trace ++ [actionReply execution action hidden] := by
  cases action with
  | program input => rfl
  | update candidate replacement proof =>
    by_cases accepted : execution.system.checker execution.system.machine candidate = true
    · simp [YanSonuclar.oneTurn, actionReply, accepted]
    · simp [YanSonuclar.oneTurn, actionReply, accepted]

def executionInputs {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (strategy : ExecutionStrategy Open Hidden Visible) (secrets : Nat → Hidden) :
    Nat → Nat → List (ExecutionStrategy Open Hidden Visible × Hidden)
  | 0, _ => []
  | remaining + 1, offset =>
    (strategy, secrets offset) :: executionInputs strategy secrets remaining (offset + 1)

def executionChoices {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (strategy : ExecutionStrategy Open Hidden Visible)
    (secretLeft secretRight : Nat → Hidden) :
    Nat → Nat → List (ExecutionStrategy Open Hidden Visible × Hidden × Hidden)
  | 0, _ => []
  | remaining + 1, offset =>
    (strategy, secretLeft offset, secretRight offset) ::
      executionChoices strategy secretLeft secretRight remaining (offset + 1)

theorem executionChoices_left {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (strategy : ExecutionStrategy Open Hidden Visible)
    (secretLeft secretRight : Nat → Hidden) (turns offset : Nat) :
    leftInputs (executionChoices strategy secretLeft secretRight turns offset) =
      executionInputs strategy secretLeft turns offset := by
  induction turns generalizing offset with
  | zero => rfl
  | succ remaining inductionHypothesis =>
    change (strategy, secretLeft offset) ::
        leftInputs (executionChoices strategy secretLeft secretRight remaining (offset + 1)) =
      (strategy, secretLeft offset) ::
        executionInputs strategy secretLeft remaining (offset + 1)
    rw [inductionHypothesis (offset + 1)]

theorem executionChoices_right {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (strategy : ExecutionStrategy Open Hidden Visible)
    (secretLeft secretRight : Nat → Hidden) (turns offset : Nat) :
    rightInputs (executionChoices strategy secretLeft secretRight turns offset) =
      executionInputs strategy secretRight turns offset := by
  induction turns generalizing offset with
  | zero => rfl
  | succ remaining inductionHypothesis =>
    change (strategy, secretRight offset) ::
        rightInputs (executionChoices strategy secretLeft secretRight remaining (offset + 1)) =
      (strategy, secretRight offset) ::
        executionInputs strategy secretRight remaining (offset + 1)
    rw [inductionHypothesis (offset + 1)]

theorem execution_trace_bridge {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (strategy : ExecutionStrategy Open Hidden Visible)
    (secrets : Nat → Hidden) (turns offset : Nat)
    (execution : YanSonuclar.Execution Open Hidden Visible) :
    (YanSonuclar.runFrom strategy secrets turns offset execution).trace =
      execution.trace ++ outputs executionProgram execution
        (executionInputs strategy secrets turns offset) := by
  induction turns generalizing execution offset with
  | zero => simp [YanSonuclar.runFrom, executionInputs, outputs]
  | succ remaining inductionHypothesis =>
    let action := strategy execution.system execution.trace
    let updated := YanSonuclar.oneTurn execution action (secrets offset)
    calc
      (YanSonuclar.runFrom strategy secrets (remaining + 1) offset execution).trace
          = (YanSonuclar.runFrom strategy secrets remaining (offset + 1) updated).trace := rfl
      _ = updated.trace ++ outputs executionProgram updated
            (executionInputs strategy secrets remaining (offset + 1)) :=
          inductionHypothesis (offset + 1) updated
      _ = (execution.trace ++ [actionReply execution action (secrets offset)]) ++
            outputs executionProgram updated
              (executionInputs strategy secrets remaining (offset + 1)) := by
          rw [show updated.trace = execution.trace ++
            [actionReply execution action (secrets offset)] from
              actionReply_appended execution action (secrets offset)]
      _ = execution.trace ++ outputs executionProgram execution
            (executionInputs strategy secrets (remaining + 1) offset) := by
          simp [executionInputs, outputs, executionProgram, updated, action,
            List.append_assoc]

theorem execution_d1_as_core {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (system : YanSonuclar.Public Open Hidden Visible)
    (left right : system.machine.State) (paired : system.machine.rel left right)
    (strategy : ExecutionStrategy Open Hidden Visible)
    (hiddenLeft hiddenRight : Nat → Hidden) (turns : Nat) :
    (YanSonuclar.runFrom strategy hiddenLeft turns 0 ⟨system, left, []⟩).trace =
      (YanSonuclar.runFrom strategy hiddenRight turns 0 ⟨system, right, []⟩).trace := by
  have related : executionRelated (⟨system, left, []⟩ :
      YanSonuclar.Execution Open Hidden Visible) ⟨system, right, []⟩ :=
    ⟨system, left, right, [], rfl, rfl, paired⟩
  have core := (valid_observationally_equal executionProgram executionRelated
    executionProgram_valid ⟨system, left, []⟩ ⟨system, right, []⟩ related)
      (executionChoices strategy hiddenLeft hiddenRight turns 0)
  rw [executionChoices_left, executionChoices_right] at core
  have leftBridge := execution_trace_bridge strategy hiddenLeft turns 0
    (⟨system, left, []⟩ : YanSonuclar.Execution Open Hidden Visible)
  have rightBridge := execution_trace_bridge strategy hiddenRight turns 0
    (⟨system, right, []⟩ : YanSonuclar.Execution Open Hidden Visible)
  simpa [leftBridge, rightBridge] using core

end Kafes.ModelBirlik
