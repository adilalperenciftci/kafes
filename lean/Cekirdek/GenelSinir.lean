import Cekirdek.Gecis

universe u v w z

namespace Kafes.GenelSinir

variable {State : Type u} {Public : Type v} {Secret : Type w} {Output : Type z}

structure Event (State : Type u) (Public : Type v) (Secret : Type w)
    (Output : Type z) where
  proposal : Proposal State Public Secret Output
  input : Public
  accepted : Bool
  output : Output

abbrev History (State : Type u) (Public : Type v) (Secret : Type w)
    (Output : Type z) := List (Event State Public Secret Output)

abbrev Rule (State : Type u) (Public : Type v) (Secret : Type w)
    (Output : Type z) :=
  History State Public Secret Output → Proposal State Public Secret Output → Bool

structure Execution (State : Type u) (Public : Type v) (Secret : Type w)
    (Output : Type z) where
  program : Program State Public Secret Output
  state : State
  history : History State Public Secret Output

theorem execution_ext (left right : Execution State Public Secret Output)
    (program : left.program = right.program) (state : left.state = right.state)
    (history : left.history = right.history) : left = right := by
  cases left
  cases right
  cases program
  cases state
  cases history
  rfl

def advance (rule : Rule State Public Secret Output)
    (proposal : Proposal State Public Secret Output) (input : Public)
    (hidden : Secret) (execution : Execution State Public Secret Output) :
    Execution State Public Secret Output :=
  let accepted := rule execution.history proposal
  let program := if accepted then proposal.payload.target.program else execution.program
  let state := if accepted then proposal.payload.migrate execution.state else execution.state
  let result := program.step state input hidden
  ⟨program, result.1, ⟨proposal, input, accepted, result.2⟩ :: execution.history⟩

def run (rule : Rule State Public Secret Output)
    (attacker : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput : Nat → Public) (secretInput : Nat → Secret)
    (initial : Program State Public Secret Output) (start : State) :
    Nat → Execution State Public Secret Output
  | 0 => ⟨initial, start, []⟩
  | steps + 1 =>
    let previous := run rule attacker publicInput secretInput initial start steps
    advance rule (attacker previous.history) (publicInput steps)
      (secretInput steps) previous

def traceHistory (history : History State Public Secret Output) :
    List (Bool × Output) :=
  history.reverse.map fun entry => (entry.accepted, entry.output)

def publicTrace (execution : Execution State Public Secret Output) :
    List (Bool × Output) := traceHistory execution.history

def forwardRun (steps : Nat) (rule : Rule State Public Secret Output)
    (attacker : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hidden : Nat → Secret)
    (execution : Execution State Public Secret Output) (offset : Nat) :
    Execution State Public Secret Output :=
  match steps with
  | 0 => execution
  | remaining + 1 =>
    let next := advance rule (attacker execution.history)
      (publicInput offset) (hidden offset) execution
    forwardRun remaining rule attacker publicInput hidden next (offset + 1)

theorem forward_add (steps extra : Nat)
    (rule : Rule State Public Secret Output)
    (attacker : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hidden : Nat → Secret)
    (execution : Execution State Public Secret Output) (offset : Nat) :
    forwardRun (steps + extra) rule attacker publicInput hidden execution offset =
      forwardRun extra rule attacker publicInput hidden
        (forwardRun steps rule attacker publicInput hidden execution offset)
        (offset + steps) := by
  induction steps generalizing execution offset with
  | zero => simp only [Nat.zero_add, Nat.add_zero, forwardRun]
  | succ steps inductionHypothesis =>
    let next := advance rule (attacker execution.history)
      (publicInput offset) (hidden offset) execution
    have compositional := inductionHypothesis next (offset + 1)
    have sameOffset : (offset + 1) + steps = offset + (steps + 1) := by
      omega
    simpa only [Nat.succ_add, forwardRun, sameOffset] using compositional

theorem forward_eq_run (rule : Rule State Public Secret Output)
    (attacker : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hidden : Nat → Secret)
    (initial : Program State Public Secret Output) (start : State)
    (steps : Nat) :
    forwardRun steps rule attacker publicInput hidden ⟨initial, start, []⟩ 0 =
      run rule attacker publicInput hidden initial start steps := by
  induction steps with
  | zero => rfl
  | succ steps inductionHypothesis =>
    calc
      forwardRun (steps + 1) rule attacker publicInput hidden ⟨initial, start, []⟩ 0 =
          forwardRun 1 rule attacker publicInput hidden
            (forwardRun steps rule attacker publicInput hidden ⟨initial, start, []⟩ 0)
            (0 + steps) := forward_add steps 1 rule attacker publicInput hidden
              ⟨initial, start, []⟩ 0
      _ = run rule attacker publicInput hidden initial start (steps + 1) := by
        rw [inductionHypothesis]
        simp only [Nat.zero_add, forwardRun, run]

def certificateAt (initial : Version State Public Secret Output) :
    History State Public Secret Output → Version State Public Secret Output
  | [] => initial
  | entry :: older => promote (certificateAt initial older) entry.proposal

def certifiedRule (initial : Version State Public Secret Output) :
    Rule State Public Secret Output :=
  fun history proposal => decision (certificateAt initial history) proposal

def certifiedAttacker
    (attacker : List (Bool × Output) → Proposal State Public Secret Output) :
    History State Public Secret Output → Proposal State Public Secret Output :=
  fun history => attacker (traceHistory history)

theorem certified_advance (initial : Version State Public Secret Output)
    (execution : Execution State Public Secret Output)
    (programMatches : execution.program =
      (certificateAt initial execution.history).description.program)
    (proposal : Proposal State Public Secret Output) (input : Public)
    (hidden : Secret) :
    let version := certificateAt initial execution.history
    let next := advance (certifiedRule initial) proposal input hidden execution
    let updated := promote version proposal
    let result := updated.description.program.step
      (movedState version proposal execution.state) input hidden
    next.program = updated.description.program ∧
      next.state = result.1 ∧
      traceHistory next.history = traceHistory execution.history ++
        [(decision version proposal, result.2)] ∧
      certificateAt initial next.history = updated := by
  let version := certificateAt initial execution.history
  have matchesVersion : execution.program = version.description.program := programMatches
  cases accepted : decision version proposal with
  | false =>
    simp [advance, certificateAt, certifiedRule, traceHistory,
      List.reverse_cons, List.map_append, promote, movedState,
      version, matchesVersion, accepted]
  | true =>
    simp [advance, certificateAt, certifiedRule, traceHistory,
      List.reverse_cons, List.map_append, promote, movedState,
      version, accepted]

theorem certified_forward_bridge
    (initial : Version State Public Secret Output)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hidden : Nat → Secret)
    (steps : Nat) (execution : Execution State Public Secret Output)
    (offset : Nat)
    (programMatches : execution.program =
      (certificateAt initial execution.history).description.program) :
    Kafes.run steps attacker publicInput hidden
      (certificateAt initial execution.history) execution.state
      (traceHistory execution.history) offset =
    traceHistory (forwardRun steps (certifiedRule initial)
      (certifiedAttacker attacker) publicInput hidden execution offset).history := by
  induction steps generalizing execution offset with
  | zero => rfl
  | succ steps inductionHypothesis =>
    let version := certificateAt initial execution.history
    let proposal := attacker (traceHistory execution.history)
    let next := advance (certifiedRule initial) proposal
      (publicInput offset) (hidden offset) execution
    let updated := promote version proposal
    let result := updated.description.program.step
      (movedState version proposal execution.state)
      (publicInput offset) (hidden offset)
    have oneStep := certified_advance initial execution programMatches
      proposal (publicInput offset) (hidden offset)
    have nextProgram : next.program = updated.description.program := oneStep.1
    have nextState : next.state = result.1 := oneStep.2.1
    have nextTrace : traceHistory next.history =
        traceHistory execution.history ++ [(decision version proposal, result.2)] :=
      oneStep.2.2.1
    have nextVersion : certificateAt initial next.history = updated := oneStep.2.2.2
    have nextMatches : next.program =
        (certificateAt initial next.history).description.program :=
      nextProgram.trans (congrArg (fun current => current.description.program)
        nextVersion.symm)
    calc
      Kafes.run (steps + 1) attacker publicInput hidden version execution.state
          (traceHistory execution.history) offset =
          Kafes.run steps attacker publicInput hidden updated result.1
            (traceHistory execution.history ++
              [(decision version proposal, result.2)]) (offset + 1) := by
              rfl
      _ = Kafes.run steps attacker publicInput hidden
          (certificateAt initial next.history) next.state
          (traceHistory next.history) (offset + 1) := by
            rw [nextVersion, nextState, nextTrace]
      _ = traceHistory (forwardRun steps (certifiedRule initial)
          (certifiedAttacker attacker) publicInput hidden next (offset + 1)).history :=
            inductionHypothesis next (offset + 1) nextMatches
      _ = traceHistory (forwardRun (steps + 1) (certifiedRule initial)
          (certifiedAttacker attacker) publicInput hidden execution offset).history := by
            rfl

theorem certified_run_bridge
    (initial : Version State Public Secret Output) (start : State)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hidden : Nat → Secret)
    (steps : Nat) :
    Kafes.run steps attacker publicInput hidden initial start [] 0 =
      publicTrace (run (certifiedRule initial) (certifiedAttacker attacker)
        publicInput hidden initial.description.program start steps) := by
  have bridge := certified_forward_bridge initial attacker publicInput hidden
    steps ⟨initial.description.program, start, []⟩ 0 rfl
  simpa [certificateAt, traceHistory, publicTrace,
    forward_eq_run] using bridge

def Follows (rule : Rule State Public Secret Output) :
    History State Public Secret Output → Prop
  | [] => True
  | entry :: older =>
    Follows rule older ∧ rule older entry.proposal = entry.accepted

theorem run_follows (rule : Rule State Public Secret Output)
    (attacker : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hidden : Nat → Secret)
    (initial : Program State Public Secret Output) (start : State)
    (steps : Nat) :
    Follows rule (run rule attacker publicInput hidden initial start steps).history := by
  induction steps with
  | zero => trivial
  | succ steps inductionHypothesis =>
    let previous := run rule attacker publicInput hidden initial start steps
    change Follows rule
      (advance rule (attacker previous.history) (publicInput steps)
        (hidden steps) previous).history
    exact ⟨inductionHypothesis, rfl⟩

theorem run_replay (rule alternative : Rule State Public Secret Output)
    (attacker : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hidden : Nat → Secret)
    (initial : Program State Public Secret Output) (start : State)
    (steps : Nat)
    (follows : Follows alternative
      (run rule attacker publicInput hidden initial start steps).history) :
    run alternative attacker publicInput hidden initial start steps =
      run rule attacker publicInput hidden initial start steps := by
  induction steps with
  | zero => rfl
  | succ steps inductionHypothesis =>
    let previous := run rule attacker publicInput hidden initial start steps
    have parts : Follows alternative previous.history ∧
        alternative previous.history (attacker previous.history) =
          rule previous.history (attacker previous.history) := by
      simpa only [run, advance, Follows] using follows
    have equalPrevious := inductionHypothesis parts.1
    change advance alternative
        (attacker (run alternative attacker publicInput hidden initial start steps).history)
        (publicInput steps) (hidden steps)
        (run alternative attacker publicInput hidden initial start steps) =
      advance rule (attacker previous.history) (publicInput steps)
        (hidden steps) previous
    rw [equalPrevious]
    change advance alternative (attacker previous.history) (publicInput steps)
        (hidden steps) previous =
      advance rule (attacker previous.history) (publicInput steps)
        (hidden steps) previous
    simp only [advance, parts.2]

theorem run_history_length (rule : Rule State Public Secret Output)
    (attacker : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hidden : Nat → Secret)
    (initial : Program State Public Secret Output) (start : State)
    (steps : Nat) :
    (run rule attacker publicInput hidden initial start steps).history.length = steps := by
  induction steps with
  | zero => rfl
  | succ steps inductionHypothesis =>
    simpa only [run, advance, List.length_cons] using
      congrArg Nat.succ inductionHypothesis

theorem run_prefix (rule : Rule State Public Secret Output)
    (attacker replacement : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput replacedPublic : Nat → Public)
    (hidden replacedHidden : Nat → Secret)
    (initial : Program State Public Secret Output) (start : State)
    (steps : Nat)
    (sameAttacker : ∀ history, history.length < steps →
      replacement history = attacker history)
    (samePublic : ∀ index, index < steps →
      replacedPublic index = publicInput index)
    (sameHidden : ∀ index, index < steps →
      replacedHidden index = hidden index) :
    run rule replacement replacedPublic replacedHidden initial start steps =
      run rule attacker publicInput hidden initial start steps := by
  induction steps with
  | zero => rfl
  | succ steps inductionHypothesis =>
    have shorter : ∀ index, index < steps → index < steps + 1 := by
      intro index smaller
      exact Nat.lt_trans smaller (Nat.lt_succ_self steps)
    have previous := inductionHypothesis
      (fun history smaller => sameAttacker history (shorter _ smaller))
      (fun index smaller => samePublic index (shorter _ smaller))
      (fun index smaller => sameHidden index (shorter _ smaller))
    change advance rule
        (replacement (run rule replacement replacedPublic replacedHidden
          initial start steps).history)
        (replacedPublic steps) (replacedHidden steps)
        (run rule replacement replacedPublic replacedHidden initial start steps) =
      advance rule
        (attacker (run rule attacker publicInput hidden initial start steps).history)
        (publicInput steps) (hidden steps)
        (run rule attacker publicInput hidden initial start steps)
    rw [previous]
    rw [sameAttacker _ (by rw [run_history_length]; exact Nat.lt_succ_self steps),
      samePublic steps (Nat.lt_succ_self steps),
      sameHidden steps (Nat.lt_succ_self steps)]

def overwrite (stream : Nat → State) (index : Nat) (value : State) : Nat → State :=
  fun position => if position = index then value else stream position

def reroute (attacker : History State Public Secret Output →
    Proposal State Public Secret Output) (steps : Nat)
    (proposal : Proposal State Public Secret Output) :
    History State Public Secret Output → Proposal State Public Secret Output :=
  fun history => if history.length < steps then attacker history else proposal

theorem reroute_prefix (rule : Rule State Public Secret Output)
    (attacker : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hidden : Nat → Secret)
    (initial : Program State Public Secret Output) (start : State)
    (steps : Nat) (proposal : Proposal State Public Secret Output)
    (input : Public) (secret : Secret) :
    run rule (reroute attacker steps proposal)
        (overwrite publicInput steps input) (overwrite hidden steps secret)
        initial start steps =
      run rule attacker publicInput hidden initial start steps := by
  apply run_prefix
  · intro history smaller
    simp [reroute, smaller]
  · intro index smaller
    simp [overwrite, Nat.ne_of_lt smaller]
  · intro index smaller
    simp [overwrite, Nat.ne_of_lt smaller]

def noop (program : Program State Public Secret Output) :
    Proposal State Public Secret Output :=
  { payload := { target := { program := program, relation := fun _ _ => True }
                 migrate := id }
    newVerifier := none }

theorem advance_noop (rule : Rule State Public Secret Output)
    (program : Program State Public Secret Output) (state : State)
    (history : History State Public Secret Output) (input : Public)
    (hidden : Secret) :
    advance rule (noop program) input hidden ⟨program, state, history⟩ =
      ⟨program, (program.step state input hidden).1,
        ⟨noop program, input, rule history (noop program),
          (program.step state input hidden).2⟩ :: history⟩ := by
  cases accepted : rule history (noop program) <;>
    simp only [noop] at accepted <;>
    simp [advance, noop, accepted]

def CoReach (initial : Program State Public Secret Output) (start : State)
    (history : History State Public Secret Output)
    (program : Program State Public Secret Output) (left right : State) : Prop :=
  ∃ (rule : Rule State Public Secret Output)
    (attacker : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput : Nat → Public) (leftSecret rightSecret : Nat → Secret)
    (steps : Nat),
    let leftRun := run rule attacker publicInput leftSecret initial start steps
    let rightRun := run rule attacker publicInput rightSecret initial start steps
    leftRun.history = history ∧ rightRun.history = history ∧
      leftRun.program = program ∧ rightRun.program = program ∧
      leftRun.state = left ∧ rightRun.state = right

def Live (initial : Program State Public Secret Output) (start : State)
    (rule : Rule State Public Secret Output)
    (program : Program State Public Secret Output) (left right : State) : Prop :=
  ∃ history, CoReach initial start history program left right ∧
    Follows rule history

def Boundary (initial : Program State Public Secret Output) (start : State)
    (history : History State Public Secret Output)
    (proposal : Proposal State Public Secret Output) : Prop :=
  ∀ program left right, CoReach initial start history program left right →
    ObservationallyEqual proposal.payload.target.program
      (proposal.payload.migrate left) (proposal.payload.migrate right)

def HistoricalRelation (initial : Program State Public Secret Output)
    (start : State) (history : History State Public Secret Output) :
    State → State → Prop :=
  fun left right => ∃ program, CoReach initial start history program left right

theorem boundary_iff_transition_safe
    (initial : Program State Public Secret Output) (start : State)
    (history : History State Public Secret Output)
    (proposal : Proposal State Public Secret Output) :
    Boundary initial start history proposal ↔
      TransitionSafe (HistoricalRelation initial start history)
        proposal.payload.target.program proposal.payload.migrate := by
  constructor
  · intro bound left right ⟨program, reachable⟩
    exact bound program left right reachable
  · intro transition program left right reachable
    exact transition left right ⟨program, reachable⟩

theorem boundary_iff_certificate
    (initial : Program State Public Secret Output) (start : State)
    (history : History State Public Secret Output)
    (proposal : Proposal State Public Secret Output) :
    Boundary initial start history proposal ↔
      ∃ relation : State → State → Prop,
        Valid proposal.payload.target.program relation ∧
          ∀ left right, HistoricalRelation initial start history left right →
            relation (proposal.payload.migrate left)
              (proposal.payload.migrate right) :=
  (boundary_iff_transition_safe initial start history proposal).trans
    (transition_safe_iff_certificate
      (HistoricalRelation initial start history)
      proposal.payload.target.program proposal.payload.migrate)

theorem certified_accept_with_coverage
    (initial : Program State Public Secret Output) (start : State)
    (history : History State Public Secret Output)
    (version : Version State Public Secret Output)
    (proposal : Proposal State Public Secret Output)
    (covered : ∀ program left right,
      CoReach initial start history program left right →
        version.description.relation left right)
    (accepted : decision version proposal = true) :
    Boundary initial start history proposal := by
  intro program left right reachable
  have validAndBridge := version.verifier.sound version.description
    proposal.payload accepted
  exact valid_observationally_equal proposal.payload.target.program
    proposal.payload.target.relation validAndBridge.1 _ _
      (validAndBridge.2 left right (covered program left right reachable))

noncomputable def upperRule (initial : Program State Public Secret Output)
    (start : State) : Rule State Public Secret Output :=
  fun history proposal => by
    classical
    exact decide (Boundary initial start history proposal)

def Safe (initial : Program State Public Secret Output) (start : State)
    (rule : Rule State Public Secret Output) : Prop :=
  ∀ steps attacker publicInput leftSecret rightSecret,
    (run rule attacker publicInput leftSecret initial start steps).history =
      (run rule attacker publicInput rightSecret initial start steps).history

def VisibleSafe (initial : Program State Public Secret Output) (start : State)
    (rule : Rule State Public Secret Output) : Prop :=
  ∀ steps attacker publicInput leftSecret rightSecret,
    publicTrace (run rule attacker publicInput leftSecret initial start steps) =
      publicTrace (run rule attacker publicInput rightSecret initial start steps)

theorem advance_history_of_visible
    (rule : Rule State Public Secret Output)
    (proposal : Proposal State Public Secret Output) (input : Public)
    (hiddenLeft hiddenRight : Secret)
    (left right : Execution State Public Secret Output)
    (sameHistory : left.history = right.history)
    (sameVisible : publicTrace (advance rule proposal input hiddenLeft left) =
      publicTrace (advance rule proposal input hiddenRight right)) :
    (advance rule proposal input hiddenLeft left).history =
      (advance rule proposal input hiddenRight right).history := by
  cases left with
  | mk leftProgram leftState leftHistory =>
    cases right with
    | mk rightProgram rightState rightHistory =>
      cases sameHistory
      have sameTail :
          [(rule leftHistory proposal,
            ((if rule leftHistory proposal then proposal.payload.target.program
              else leftProgram).step
              (if rule leftHistory proposal then proposal.payload.migrate leftState
                else leftState) input hiddenLeft).2)] =
          [(rule leftHistory proposal,
            ((if rule leftHistory proposal then proposal.payload.target.program
              else rightProgram).step
              (if rule leftHistory proposal then proposal.payload.migrate rightState
                else rightState) input hiddenRight).2)] := by
        exact List.append_cancel_left (as := traceHistory leftHistory) (by
          simpa [advance, publicTrace, traceHistory, List.reverse_cons,
            List.map_append] using sameVisible)
      have sameOutput := congrArg Prod.snd (List.cons.inj sameTail).1
      simpa only [advance] using congrArg (fun output =>
        ⟨proposal, input, rule leftHistory proposal, output⟩ :: leftHistory) sameOutput

theorem safe_iff_visible_safe
    (initial : Program State Public Secret Output) (start : State)
    (rule : Rule State Public Secret Output) :
    Safe initial start rule ↔ VisibleSafe initial start rule := by
  constructor
  · intro safe steps attacker publicInput leftSecret rightSecret
    exact congrArg traceHistory
      (safe steps attacker publicInput leftSecret rightSecret)
  · intro visible steps attacker publicInput leftSecret rightSecret
    induction steps with
    | zero => rfl
    | succ steps inductionHypothesis =>
      let previousLeft := run rule attacker publicInput leftSecret initial start steps
      let previousRight := run rule attacker publicInput rightSecret initial start steps
      change (advance rule (attacker previousLeft.history) (publicInput steps)
          (leftSecret steps) previousLeft).history =
        (advance rule (attacker previousRight.history) (publicInput steps)
          (rightSecret steps) previousRight).history
      have sameVisible := visible (steps + 1) attacker publicInput
        leftSecret rightSecret
      have matching : previousLeft.history = previousRight.history :=
        inductionHypothesis
      change publicTrace (advance rule (attacker previousLeft.history)
          (publicInput steps) (leftSecret steps) previousLeft) =
        publicTrace (advance rule (attacker previousRight.history)
          (publicInput steps) (rightSecret steps) previousRight) at sameVisible
      rw [← matching] at sameVisible ⊢
      exact advance_history_of_visible rule (attacker previousLeft.history)
        (publicInput steps) (leftSecret steps) (rightSecret steps)
        previousLeft previousRight matching sameVisible

theorem safe_next (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output)
    (safe : Safe initial start rule)
    (history : History State Public Secret Output)
    (program : Program State Public Secret Output) (left right : State)
    (reachable : CoReach initial start history program left right)
    (follows : Follows rule history)
    (proposal : Proposal State Public Secret Output) (input : Public)
    (hiddenLeft hiddenRight : Secret) :
    let accepted := rule history proposal
    let nextProgram := if accepted then proposal.payload.target.program else program
    let movedLeft := if accepted then proposal.payload.migrate left else left
    let movedRight := if accepted then proposal.payload.migrate right else right
    (nextProgram.step movedLeft input hiddenLeft).2 =
      (nextProgram.step movedRight input hiddenRight).2 ∧
    Live initial start rule nextProgram
      (nextProgram.step movedLeft input hiddenLeft).1
      (nextProgram.step movedRight input hiddenRight).1 := by
  rcases reachable with ⟨oldRule, oldAttacker, publicInput,
    leftSecret, rightSecret, steps,
    leftHistory, rightHistory, leftProgram, rightProgram, leftState, rightState⟩
  have replayLeft : run rule oldAttacker publicInput leftSecret initial start steps =
      run oldRule oldAttacker publicInput leftSecret initial start steps := by
    apply run_replay
    rw [leftHistory]
    exact follows
  have replayRight : run rule oldAttacker publicInput rightSecret initial start steps =
      run oldRule oldAttacker publicInput rightSecret initial start steps := by
    apply run_replay
    rw [rightHistory]
    exact follows
  have historyLength : history.length = steps := by
    rw [← leftHistory]
    exact run_history_length oldRule oldAttacker publicInput leftSecret initial start steps
  let attacker := reroute oldAttacker steps proposal
  let changedPublic := overwrite publicInput steps input
  let changedLeft := overwrite leftSecret steps hiddenLeft
  let changedRight := overwrite rightSecret steps hiddenRight
  have prefixLeft : run rule attacker changedPublic changedLeft initial start steps =
      ⟨program, left, history⟩ := by
    rw [reroute_prefix, replayLeft]
    exact execution_ext _ _ leftProgram leftState leftHistory
  have prefixRight : run rule attacker changedPublic changedRight initial start steps =
      ⟨program, right, history⟩ := by
    rw [reroute_prefix, replayRight]
    exact execution_ext _ _ rightProgram rightState rightHistory
  have nextLeft : run rule attacker changedPublic changedLeft initial start (steps + 1) =
      advance rule proposal input hiddenLeft ⟨program, left, history⟩ := by
    simp [run, prefixLeft, attacker, changedPublic, changedLeft,
      reroute, overwrite, historyLength]
  have nextRight : run rule attacker changedPublic changedRight initial start (steps + 1) =
      advance rule proposal input hiddenRight ⟨program, right, history⟩ := by
    simp [run, prefixRight, attacker, changedPublic, changedRight,
      reroute, overwrite, historyLength]
  let accepted := rule history proposal
  let nextProgram := if accepted then proposal.payload.target.program else program
  let movedLeft := if accepted then proposal.payload.migrate left else left
  let movedRight := if accepted then proposal.payload.migrate right else right
  have leftHistoryNext :
      (run rule attacker changedPublic changedLeft initial start (steps + 1)).history =
        ⟨proposal, input, accepted, (nextProgram.step movedLeft input hiddenLeft).2⟩ ::
          history := by
    rw [nextLeft]
    rfl
  have rightHistoryNext :
      (run rule attacker changedPublic changedRight initial start (steps + 1)).history =
        ⟨proposal, input, accepted, (nextProgram.step movedRight input hiddenRight).2⟩ ::
          history := by
    rw [nextRight]
    rfl
  have bothHistories := safe (steps + 1) attacker changedPublic changedLeft changedRight
  have sameOutput : (nextProgram.step movedLeft input hiddenLeft).2 =
      (nextProgram.step movedRight input hiddenRight).2 := by
    have heads := (List.cons.inj
      (leftHistoryNext.symm.trans (bothHistories.trans rightHistoryNext))).1
    exact congrArg Event.output heads
  refine ⟨sameOutput, ?_⟩
  refine ⟨(run rule attacker changedPublic changedLeft initial start (steps + 1)).history,
    ?_, run_follows rule attacker changedPublic changedLeft initial start (steps + 1)⟩
  refine ⟨rule, attacker, changedPublic, changedLeft, changedRight, steps + 1,
    rfl, bothHistories.symm, ?_, ?_, ?_, ?_⟩
  · rw [nextLeft]
    rfl
  · rw [nextRight]
    rfl
  · rw [nextLeft]
    rfl
  · rw [nextRight]
    rfl

def Local (initial : Program State Public Secret Output) (start : State)
    (rule : Rule State Public Secret Output) : Prop :=
  ∀ history proposal, Follows rule history → rule history proposal = true →
    Boundary initial start history proposal

theorem upperRule_local (initial : Program State Public Secret Output)
    (start : State) : Local initial start (upperRule initial start) := by
  intro history proposal _ accepted
  classical
  simpa only [upperRule, decide_eq_true_eq] using accepted

theorem safe_of_local (initial : Program State Public Secret Output)
    (start : State)
    (initialSafe : ObservationallyEqual initial start start)
    (rule : Rule State Public Secret Output)
    (localRule : Local initial start rule) : Safe initial start rule := by
  intro steps attacker publicInput leftSecret rightSecret
  have invariant : ∀ turns,
      let leftRun := run rule attacker publicInput leftSecret initial start turns
      let rightRun := run rule attacker publicInput rightSecret initial start turns
      leftRun.history = rightRun.history ∧
        leftRun.program = rightRun.program ∧
        ObservationallyEqual leftRun.program leftRun.state rightRun.state := by
    intro turns
    induction turns with
    | zero => exact ⟨rfl, rfl, initialSafe⟩
    | succ turns inductionHypothesis =>
      let leftRun := run rule attacker publicInput leftSecret initial start turns
      let rightRun := run rule attacker publicInput rightSecret initial start turns
      have same := inductionHypothesis
      have sameHistory : leftRun.history = rightRun.history := same.1
      have sameProgram : leftRun.program = rightRun.program := same.2.1
      have previousSafe : ObservationallyEqual leftRun.program
          leftRun.state rightRun.state := same.2.2
      let proposal := attacker leftRun.history
      have reachable : CoReach initial start leftRun.history leftRun.program
          leftRun.state rightRun.state := by
        refine ⟨rule, attacker, publicInput, leftSecret, rightSecret, turns, ?_⟩
        exact ⟨rfl, sameHistory.symm, rfl, sameProgram.symm, rfl, rfl⟩
      have updatedSafe : ObservationallyEqual
          (if rule leftRun.history proposal then proposal.payload.target.program
            else leftRun.program)
          (if rule leftRun.history proposal then proposal.payload.migrate leftRun.state
            else leftRun.state)
          (if rule leftRun.history proposal then proposal.payload.migrate rightRun.state
            else rightRun.state) := by
        cases accepted : rule leftRun.history proposal with
        | false => exact previousSafe
        | true =>
          exact localRule _ _ (run_follows rule attacker publicInput leftSecret
            initial start turns) accepted _ _ _ reachable
      have oneStep := (observationally_equal_valid _ _ _ updatedSafe)
        (publicInput turns) (leftSecret turns) (rightSecret turns)
      change (advance rule (attacker leftRun.history) (publicInput turns)
          (leftSecret turns) leftRun).history =
          (advance rule (attacker rightRun.history) (publicInput turns)
            (rightSecret turns) rightRun).history ∧
        (advance rule (attacker leftRun.history) (publicInput turns)
          (leftSecret turns) leftRun).program =
          (advance rule (attacker rightRun.history) (publicInput turns)
            (rightSecret turns) rightRun).program ∧
        ObservationallyEqual
          (advance rule (attacker leftRun.history) (publicInput turns)
            (leftSecret turns) leftRun).program
          (advance rule (attacker leftRun.history) (publicInput turns)
            (leftSecret turns) leftRun).state
          (advance rule (attacker rightRun.history) (publicInput turns)
            (rightSecret turns) rightRun).state
      refine ⟨?_, ?_, ?_⟩
      · simpa only [advance, ← sameHistory, ← sameProgram] using
          congrArg (fun output =>
            ⟨proposal, publicInput turns, rule leftRun.history proposal, output⟩ ::
              leftRun.history) oneStep.1
      · simp only [advance, ← sameHistory, ← sameProgram]
      · simpa only [advance, ← sameHistory, ← sameProgram] using oneStep.2
  exact (invariant steps).1

theorem upperRule_safe (initial : Program State Public Secret Output)
    (start : State) (initialSafe : ObservationallyEqual initial start start) :
    Safe initial start (upperRule initial start) :=
  safe_of_local initial start initialSafe _ (upperRule_local initial start)

theorem upperRule_visible_safe
    (initial : Program State Public Secret Output) (start : State)
    (initialSafe : ObservationallyEqual initial start start) :
    VisibleSafe initial start (upperRule initial start) :=
  (safe_iff_visible_safe initial start (upperRule initial start)).mp
    (upperRule_safe initial start initialSafe)

theorem live_valid (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output)
    (safe : Safe initial start rule)
    (program : Program State Public Secret Output) :
    Valid program (Live initial start rule program) := by
  intro left right related input hiddenLeft hiddenRight
  rcases related with ⟨history, reachable, follows⟩
  have oneStep := safe_next initial start rule safe history program left right
    reachable follows (noop program) input hiddenLeft hiddenRight
  cases accepted : rule history (noop program) <;>
    simp only [noop] at accepted <;>
    simpa [noop, accepted] using oneStep

theorem live_observationally_equal
    (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output)
    (safe : Safe initial start rule)
    (program : Program State Public Secret Output) (left right : State)
    (related : Live initial start rule program left right) :
    ObservationallyEqual program left right :=
  valid_observationally_equal program (Live initial start rule program)
    (live_valid initial start rule safe program) left right related

theorem local_of_safe (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output)
    (safe : Safe initial start rule) : Local initial start rule := by
  intro history proposal follows accepted program left right reachable choices
  cases choices with
  | nil => rfl
  | cons head tail =>
    rcases head with ⟨input, hiddenLeft, hiddenRight⟩
    have oneStep := safe_next initial start rule safe history program left right
      reachable follows proposal input hiddenLeft hiddenRight
    have next :
        (proposal.payload.target.program.step
          (proposal.payload.migrate left) input hiddenLeft).2 =
          (proposal.payload.target.program.step
            (proposal.payload.migrate right) input hiddenRight).2 ∧
        Live initial start rule proposal.payload.target.program
          (proposal.payload.target.program.step
            (proposal.payload.migrate left) input hiddenLeft).1
          (proposal.payload.target.program.step
            (proposal.payload.migrate right) input hiddenRight).1 := by
      simpa only [accepted, ↓reduceIte] using oneStep
    have remaining := live_observationally_equal initial start rule safe
      proposal.payload.target.program _ _ next.2 tail
    change (proposal.payload.target.program.step
        (proposal.payload.migrate left) input hiddenLeft).2 ::
          outputs proposal.payload.target.program
            (proposal.payload.target.program.step
              (proposal.payload.migrate left) input hiddenLeft).1
            (leftInputs tail) =
      (proposal.payload.target.program.step
        (proposal.payload.migrate right) input hiddenRight).2 ::
          outputs proposal.payload.target.program
            (proposal.payload.target.program.step
              (proposal.payload.migrate right) input hiddenRight).1
            (rightInputs tail)
    rw [next.1, remaining]

theorem safe_iff_local (initial : Program State Public Secret Output)
    (start : State) (initialSafe : ObservationallyEqual initial start start)
    (rule : Rule State Public Secret Output) :
    Safe initial start rule ↔ Local initial start rule :=
  ⟨local_of_safe initial start rule,
    safe_of_local initial start initialSafe rule⟩

theorem visible_safe_iff_local
    (initial : Program State Public Secret Output) (start : State)
    (initialSafe : ObservationallyEqual initial start start)
    (rule : Rule State Public Secret Output) :
    VisibleSafe initial start rule ↔ Local initial start rule :=
  (safe_iff_visible_safe initial start rule).symm.trans
    (safe_iff_local initial start initialSafe rule)

theorem certified_run_safe_of_semantic_safe
    (initial : Version State Public Secret Output) (start : State)
    (semanticSafe : Safe initial.description.program start (certifiedRule initial))
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hiddenLeft hiddenRight : Nat → Secret)
    (steps : Nat) :
    Kafes.run steps attacker publicInput hiddenLeft initial start [] 0 =
      Kafes.run steps attacker publicInput hiddenRight initial start [] 0 := by
  rw [certified_run_bridge, certified_run_bridge]
  exact congrArg traceHistory
    (semanticSafe steps (certifiedAttacker attacker) publicInput hiddenLeft hiddenRight)

theorem upperRule_dominates_reachable
    (initial : Program State Public Secret Output) (start : State)
    (rule : Rule State Public Secret Output)
    (safe : Safe initial start rule)
    (history : History State Public Secret Output)
    (proposal : Proposal State Public Secret Output)
    (follows : Follows rule history) (accepted : rule history proposal = true) :
    upperRule initial start history proposal = true := by
  classical
  simpa only [upperRule, decide_eq_true_eq] using
    (local_of_safe initial start rule safe history proposal follows accepted)

theorem upperRule_dominates_visible_safe
    (initial : Program State Public Secret Output) (start : State)
    (rule : Rule State Public Secret Output)
    (safe : VisibleSafe initial start rule)
    (history : History State Public Secret Output)
    (proposal : Proposal State Public Secret Output)
    (follows : Follows rule history) (accepted : rule history proposal = true) :
    upperRule initial start history proposal = true :=
  upperRule_dominates_reachable initial start rule
    ((safe_iff_visible_safe initial start rule).mpr safe)
    history proposal follows accepted

theorem extra_accept_has_d1_counterstrategy
    (initial : Program State Public Secret Output) (start : State)
    (rule : Rule State Public Secret Output)
    (history : History State Public Secret Output)
    (proposal : Proposal State Public Secret Output)
    (follows : Follows rule history) (accepted : rule history proposal = true)
    (extra : ¬ Boundary initial start history proposal) :
    ∃ steps attacker publicInput leftSecret rightSecret,
      (run rule attacker publicInput leftSecret initial start steps).history ≠
        (run rule attacker publicInput rightSecret initial start steps).history := by
  classical
  apply Classical.byContradiction
  intro noCounterstrategy
  have safe : Safe initial start rule := by
    intro steps attacker publicInput leftSecret rightSecret
    apply Classical.byContradiction
    intro difference
    exact noCounterstrategy
      ⟨steps, attacker, publicInput, leftSecret, rightSecret, difference⟩
  exact extra (local_of_safe initial start rule safe history proposal follows accepted)

theorem extra_accept_has_visible_d1_counterstrategy
    (initial : Program State Public Secret Output) (start : State)
    (rule : Rule State Public Secret Output)
    (history : History State Public Secret Output)
    (proposal : Proposal State Public Secret Output)
    (follows : Follows rule history) (accepted : rule history proposal = true)
    (extra : ¬ Boundary initial start history proposal) :
    ∃ steps attacker publicInput leftSecret rightSecret,
      publicTrace (run rule attacker publicInput leftSecret initial start steps) ≠
        publicTrace (run rule attacker publicInput rightSecret initial start steps) := by
  classical
  apply Classical.byContradiction
  intro noCounterstrategy
  have safeVisible : VisibleSafe initial start rule := by
    intro steps attacker publicInput leftSecret rightSecret
    apply Classical.byContradiction
    intro different
    exact noCounterstrategy
      ⟨steps, attacker, publicInput, leftSecret, rightSecret, different⟩
  have safe := (safe_iff_visible_safe initial start rule).mpr safeVisible
  exact extra (local_of_safe initial start rule safe history proposal follows accepted)

def PointwiseLe (first second : Rule State Public Secret Output) : Prop :=
  ∀ history proposal, first history proposal = true → second history proposal = true

def ReachableHistory (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output)
    (history : History State Public Secret Output) : Prop :=
  ∃ attacker publicInput hidden steps,
    (run rule attacker publicInput hidden initial start steps).history = history

noncomputable def saturate (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output) :
    Rule State Public Secret Output :=
  fun history proposal => by
    classical
    exact if ReachableHistory initial start rule history then
      rule history proposal else true

theorem saturate_extends (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output) :
    PointwiseLe rule (saturate initial start rule) := by
  intro history proposal accepted
  classical
  by_cases reachable : ReachableHistory initial start rule history
  · simpa [saturate, reachable] using accepted
  · simp [saturate, reachable]

theorem saturate_off_path (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output)
    (history : History State Public Secret Output)
    (proposal : Proposal State Public Secret Output)
    (unreachable : ¬ ReachableHistory initial start rule history) :
    saturate initial start rule history proposal = true := by
  classical
  simp [saturate, unreachable]

theorem run_saturate (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output)
    (attacker : History State Public Secret Output →
      Proposal State Public Secret Output)
    (publicInput : Nat → Public) (hidden : Nat → Secret)
    (steps : Nat) :
    run (saturate initial start rule) attacker publicInput hidden initial start steps =
      run rule attacker publicInput hidden initial start steps := by
  induction steps with
  | zero => rfl
  | succ steps inductionHypothesis =>
    let previous := run rule attacker publicInput hidden initial start steps
    have reachable : ReachableHistory initial start rule previous.history :=
      ⟨attacker, publicInput, hidden, steps, rfl⟩
    have sameDecision : saturate initial start rule previous.history
        (attacker previous.history) = rule previous.history (attacker previous.history) := by
      classical
      simp [saturate, reachable]
    change advance (saturate initial start rule)
        (attacker (run (saturate initial start rule) attacker publicInput
          hidden initial start steps).history)
        (publicInput steps) (hidden steps)
        (run (saturate initial start rule) attacker publicInput hidden
          initial start steps) =
      advance rule (attacker previous.history) (publicInput steps)
        (hidden steps) previous
    rw [inductionHypothesis]
    change advance (saturate initial start rule) (attacker previous.history)
        (publicInput steps) (hidden steps) previous =
      advance rule (attacker previous.history) (publicInput steps)
        (hidden steps) previous
    simp only [advance, sameDecision]

theorem saturate_safe (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output)
    (safe : Safe initial start rule) :
    Safe initial start (saturate initial start rule) := by
  intro steps attacker publicInput hiddenLeft hiddenRight
  rw [run_saturate, run_saturate]
  exact safe steps attacker publicInput hiddenLeft hiddenRight

def PointwiseMaximal (initial : Program State Public Secret Output)
    (start : State) (rule : Rule State Public Secret Output) : Prop :=
  Safe initial start rule ∧
    ∀ larger, Safe initial start larger → PointwiseLe rule larger →
      PointwiseLe larger rule

theorem maximal_accepts_unreachable
    (initial : Program State Public Secret Output) (start : State)
    (rule : Rule State Public Secret Output)
    (maximal : PointwiseMaximal initial start rule)
    (history : History State Public Secret Output)
    (proposal : Proposal State Public Secret Output)
    (unreachable : ¬ ReachableHistory initial start rule history) :
    rule history proposal = true :=
  (maximal.2 (saturate initial start rule)
    (saturate_safe initial start rule maximal.1)
    (saturate_extends initial start rule)) history proposal
      (saturate_off_path initial start rule history proposal unreachable)

namespace Counterexample

abbrev BitRule := Rule Bool Unit Bool Bool
abbrev BitHistory := History Bool Unit Bool Bool
abbrev BitProposal := Proposal Bool Unit Bool Bool

def constantProgram : Program Bool Unit Bool Bool :=
  ⟨fun state _ _ => (state, false)⟩

def stateProgram : Program Bool Unit Bool Bool :=
  ⟨fun state _ _ => (state, state)⟩

def leakProgram : Program Bool Unit Bool Bool :=
  ⟨fun state _ secret => (state, secret)⟩

def flippedProgram : Program Bool Unit Bool Bool :=
  ⟨fun state _ _ => (state, true)⟩

def good : BitProposal :=
  { payload := { target := { program := constantProgram, relation := fun _ _ => True }
                 migrate := id }
    newVerifier := none }

def bad : BitProposal :=
  { payload := { target := { program := leakProgram, relation := fun _ _ => True }
                 migrate := id }
    newVerifier := none }

def stateProposal : BitProposal :=
  { payload := { target := { program := stateProgram, relation := Eq }
                 migrate := id }
    newVerifier := none }

def flippedProposal : BitProposal :=
  { payload := { target := { program := flippedProgram, relation := fun _ _ => True }
                 migrate := id }
    newVerifier := none }

def afterGood : BitHistory := [⟨good, (), true, false⟩]

noncomputable def goodFirst : BitRule :=
  fun history proposal => by
    classical
    exact decide (history = [] ∧ proposal = good)

noncomputable def badOffPath : BitRule :=
  fun history proposal => by
    classical
    exact decide (history = afterGood ∧ proposal = bad)

theorem constant_observationally_equal (left right : Bool) :
    ObservationallyEqual constantProgram left right := by
  intro choices
  induction choices with
  | nil => rfl
  | cons head tail inductionHypothesis =>
    rcases head with ⟨input, hiddenLeft, hiddenRight⟩
    simpa [outputs, leftInputs, rightInputs, constantProgram] using inductionHypothesis

theorem flipped_observationally_equal (left right : Bool) :
    ObservationallyEqual flippedProgram left right := by
  intro choices
  induction choices with
  | nil => rfl
  | cons head tail inductionHypothesis =>
    rcases head with ⟨input, hiddenLeft, hiddenRight⟩
    simpa [outputs, leftInputs, rightInputs, flippedProgram] using inductionHypothesis

theorem upperRule_accepts_behavior_change :
    upperRule constantProgram false ([] : BitHistory) flippedProposal = true ∧
      (constantProgram.step false () false).2 ≠
        (flippedProgram.step false () false).2 := by
  constructor
  · have bound : Boundary constantProgram false ([] : BitHistory) flippedProposal := by
      intro program left right reachable
      simpa [flippedProposal] using flipped_observationally_equal left right
    classical
    simpa only [upperRule, decide_eq_true_eq] using bound
  · simp [constantProgram, flippedProgram]

theorem goodFirst_local : Local constantProgram false goodFirst := by
  intro history proposal _ accepted program left right _
  have equalsGood : proposal = good := by
    classical
    have both : history = [] ∧ proposal = good := by
      simpa only [goodFirst, decide_eq_true_eq] using accepted
    exact both.2
  subst proposal
  simpa [good] using constant_observationally_equal left right

theorem badOffPath_local : Local constantProgram false badOffPath := by
  intro history proposal follows accepted
  have equalsHistory : history = afterGood := by
    classical
    have both : history = afterGood ∧ proposal = bad := by
      simpa only [badOffPath, decide_eq_true_eq] using accepted
    exact both.1
  subst history
  have falseAtStart : badOffPath ([] : BitHistory) good = false := by
    classical
    simp [badOffPath, afterGood]
  have acceptedAtStart : badOffPath ([] : BitHistory) good = true := follows.2
  rw [falseAtStart] at acceptedAtStart
  cases acceptedAtStart

theorem goodFirst_safe : Safe constantProgram false goodFirst :=
  safe_of_local constantProgram false
    (constant_observationally_equal false false) goodFirst goodFirst_local

theorem badOffPath_safe : Safe constantProgram false badOffPath :=
  safe_of_local constantProgram false
    (constant_observationally_equal false false) badOffPath badOffPath_local

theorem goodFirst_accepts : goodFirst ([] : BitHistory) good = true := by
  classical
  simp [goodFirst]

theorem badOffPath_accepts : badOffPath afterGood bad = true := by
  classical
  simp [badOffPath]

theorem afterGood_coreachable :
    CoReach constantProgram false afterGood constantProgram false false := by
  have leftRun : run goodFirst (fun _ => good) (fun _ => ()) (fun _ => false)
      constantProgram false 1 = ⟨constantProgram, false, afterGood⟩ := by
    classical
    simp [run, advance, goodFirst, good, constantProgram, afterGood]
  have rightRun : run goodFirst (fun _ => good) (fun _ => ()) (fun _ => true)
      constantProgram false 1 = ⟨constantProgram, false, afterGood⟩ := by
    classical
    simp [run, advance, goodFirst, good, constantProgram, afterGood]
  refine ⟨goodFirst, (fun _ => good), (fun _ => ()), (fun _ => false),
    (fun _ => true), 1, ?_⟩
  simp [leftRun, rightRun]

theorem bad_exceeds_at (history : BitHistory)
    (program : Program Bool Unit Bool Bool) (left right : Bool)
    (reachable : CoReach constantProgram false history program left right) :
    ¬ Boundary constantProgram false history bad := by
  intro boundary
  have visible := boundary program left right reachable
    [((), false, true)]
  simp [bad, leakProgram, outputs, leftInputs, rightInputs] at visible

theorem bad_exceeds_boundary : ¬ Boundary constantProgram false afterGood bad :=
  bad_exceeds_at afterGood constantProgram false false afterGood_coreachable

theorem no_pointwise_greatest :
    ¬ ∃ greatest : BitRule,
      Safe constantProgram false greatest ∧
        ∀ rule : BitRule, Safe constantProgram false rule →
          PointwiseLe rule greatest := by
  rintro ⟨greatest, safe, dominates⟩
  have firstAccepted := (dominates goodFirst goodFirst_safe)
    ([] : BitHistory) good goodFirst_accepts
  have laterAccepted := (dominates badOffPath badOffPath_safe)
    afterGood bad badOffPath_accepts
  have follows : Follows greatest afterGood := ⟨trivial, firstAccepted⟩
  exact bad_exceeds_boundary
    (local_of_safe constantProgram false greatest safe afterGood bad
      follows laterAccepted)

def Saturated (rule : BitRule) : Prop :=
  ∀ history proposal,
    ¬ ReachableHistory constantProgram false rule history →
      rule history proposal = true

theorem maximal_requires_saturation (rule : BitRule)
    (maximal : PointwiseMaximal constantProgram false rule) :
    Saturated rule := by
  intro history proposal unreachable
  exact maximal_accepts_unreachable constantProgram false rule maximal
    history proposal unreachable

theorem safe_super_run_eq (rule larger : BitRule)
    (largerSafe : Safe constantProgram false larger)
    (includes : PointwiseLe rule larger) (saturated : Saturated rule)
    (attacker : BitHistory → BitProposal) (hidden : Nat → Bool)
    (steps : Nat) :
    run larger attacker (fun _ => ()) hidden constantProgram false steps =
      run rule attacker (fun _ => ()) hidden constantProgram false steps := by
  induction steps with
  | zero => rfl
  | succ steps inductionHypothesis =>
    let previous := run rule attacker (fun _ => ()) hidden constantProgram false steps
    have sameDecision : larger previous.history (attacker previous.history) =
        rule previous.history (attacker previous.history) := by
      cases originalDecision : rule previous.history (attacker previous.history) with
      | true =>
        exact includes _ _ originalDecision
      | false =>
        by_cases largerAccepted : larger previous.history (attacker previous.history) = true
        · let child := run larger attacker (fun _ => ()) hidden constantProgram false (steps + 1)
          have childReachable : CoReach constantProgram false
              child.history child.program child.state child.state :=
            ⟨larger, attacker, (fun _ => ()), hidden, hidden, steps + 1,
              rfl, rfl, rfl, rfl, rfl, rfl⟩
          have childNotReachable :
              ¬ ReachableHistory constantProgram false rule child.history := by
            intro ⟨otherAttacker, publicInput, otherHidden, turns, historyEq⟩
            have followed : Follows rule child.history := by
              rw [← historyEq]
              exact run_follows rule otherAttacker publicInput otherHidden
                constantProgram false turns
            have decisions : rule previous.history (attacker previous.history) =
                larger previous.history (attacker previous.history) := by
              exact (show Follows rule previous.history ∧
                  rule previous.history (attacker previous.history) =
                    larger previous.history (attacker previous.history) from by
                    simpa only [child, run, inductionHypothesis, advance, Follows]
                      using followed).2
            rw [originalDecision, largerAccepted] at decisions
            cases decisions
          have childFollowed : Follows larger child.history :=
            run_follows larger attacker (fun _ => ()) hidden
              constantProgram false (steps + 1)
          have badAccepted := includes child.history bad
            (saturated child.history bad childNotReachable)
          have badBound := local_of_safe constantProgram false larger largerSafe
            child.history bad childFollowed badAccepted
          exact False.elim (bad_exceeds_at child.history child.program
            child.state child.state childReachable badBound)
        · cases outcome : larger previous.history (attacker previous.history) with
          | false => rfl
          | true => exact False.elim (largerAccepted outcome)
    change advance larger
        (attacker (run larger attacker (fun _ => ()) hidden
          constantProgram false steps).history) () (hidden steps)
        (run larger attacker (fun _ => ()) hidden constantProgram false steps) =
      advance rule (attacker previous.history) () (hidden steps) previous
    rw [inductionHypothesis]
    change advance larger (attacker previous.history) () (hidden steps) previous =
      advance rule (attacker previous.history) () (hidden steps) previous
    simp only [advance, sameDecision]

theorem safe_super_agrees_on_reachable (rule larger : BitRule)
    (largerSafe : Safe constantProgram false larger)
    (includes : PointwiseLe rule larger) (saturated : Saturated rule)
    (history : BitHistory) (proposal : BitProposal)
    (reachable : ReachableHistory constantProgram false rule history) :
    larger history proposal = rule history proposal := by
  rcases reachable with ⟨attacker, publicInput, hidden, steps, reached⟩
  have unitInputs : publicInput = (fun _ => ()) := by
    funext index
    exact Subsingleton.elim _ _
  subst publicInput
  let rerouted := reroute attacker steps proposal
  have prefixRun : run rule rerouted (fun _ => ()) hidden constantProgram false steps =
      run rule attacker (fun _ => ()) hidden constantProgram false steps := by
    apply run_prefix
    · intro earlier shorter
      simp [rerouted, reroute, shorter]
    · intro index _
      rfl
    · intro index _
      rfl
  have samePrefix := safe_super_run_eq rule larger largerSafe includes saturated
    rerouted hidden steps
  have sameNext := safe_super_run_eq rule larger largerSafe includes saturated
    rerouted hidden (steps + 1)
  have historyLength : history.length = steps := by
    rw [← reached]
    exact run_history_length rule attacker (fun _ => ()) hidden
      constantProgram false steps
  have atHistory : rerouted history = proposal := by
    simp [rerouted, reroute, historyLength]
  have reachedAgain :
      (run rule rerouted (fun _ => ()) hidden constantProgram false steps).history =
        history := by
    rw [prefixRun]
    exact reached
  have decisions := congrArg
    (fun execution : Execution Bool Unit Bool Bool =>
      execution.history.head?.map (fun event => event.accepted)) sameNext
  simpa [run, advance, samePrefix, reachedAgain, atHistory] using decisions

theorem saturated_is_maximal (rule : BitRule)
    (safe : Safe constantProgram false rule)
    (saturated : Saturated rule) :
    PointwiseMaximal constantProgram false rule := by
  refine ⟨safe, ?_⟩
  intro larger largerSafe includes history proposal accepted
  by_cases reachable : ReachableHistory constantProgram false rule history
  · exact (safe_super_agrees_on_reachable rule larger largerSafe
      includes saturated history proposal reachable).symm.trans accepted
  · exact saturated history proposal reachable

theorem maximal_iff_saturated (rule : BitRule) :
    PointwiseMaximal constantProgram false rule ↔
      Safe constantProgram false rule ∧ Saturated rule := by
  constructor
  · intro maximal
    exact ⟨maximal.1, maximal_requires_saturation rule maximal⟩
  · rintro ⟨safe, saturated⟩
    exact saturated_is_maximal rule safe saturated

theorem saturate_is_maximal (rule : BitRule)
    (safe : Safe constantProgram false rule) :
    PointwiseMaximal constantProgram false
      (saturate constantProgram false rule) := by
  apply saturated_is_maximal _
    (saturate_safe constantProgram false rule safe)
  intro history proposal unreachable
  apply saturate_off_path
  intro ⟨attacker, publicInput, hidden, steps, reached⟩
  apply unreachable
  refine ⟨attacker, publicInput, hidden, steps, ?_⟩
  rw [run_saturate]
  exact reached

theorem every_safe_rule_has_maximal_extension (rule : BitRule)
    (safe : Safe constantProgram false rule) :
    ∃ maximal : BitRule,
      PointwiseMaximal constantProgram false maximal ∧
        PointwiseLe rule maximal :=
  ⟨saturate constantProgram false rule,
    saturate_is_maximal rule safe,
    saturate_extends constantProgram false rule⟩

def memoryProgram : Program Bool Unit Bool Bool :=
  ⟨fun state _ secret => (secret, state)⟩

def memoryUpdate : BitProposal :=
  { payload := { target := { program := memoryProgram, relation := fun _ _ => True }
                 migrate := fun _ => false }
    newVerifier := none }

def memoryHistory : BitHistory := [⟨memoryUpdate, (), true, false⟩]

def memoryAttacker : BitHistory → BitProposal :=
  fun history => if history.isEmpty then memoryUpdate else noop memoryProgram

theorem memory_first (rule : BitRule)
    (accepted : rule ([] : BitHistory) memoryUpdate = true) (hidden : Bool) :
    run rule memoryAttacker (fun _ => ()) (fun _ => hidden)
      constantProgram false 1 = ⟨memoryProgram, hidden, memoryHistory⟩ := by
  have normalized := accepted
  simp only [memoryUpdate, memoryProgram] at normalized
  simp [run, advance, memoryAttacker, memoryUpdate, memoryProgram,
    constantProgram, memoryHistory, normalized]

theorem memory_second (rule : BitRule)
    (accepted : rule ([] : BitHistory) memoryUpdate = true) (hidden : Bool) :
    (run rule memoryAttacker (fun _ => ()) (fun _ => hidden)
      constantProgram false 2).history =
        ⟨noop memoryProgram, (), rule memoryHistory (noop memoryProgram), hidden⟩ ::
          memoryHistory := by
  change (advance rule
    (memoryAttacker
      (run rule memoryAttacker (fun _ => ()) (fun _ => hidden)
        constantProgram false 1).history) () hidden
    (run rule memoryAttacker (fun _ => ()) (fun _ => hidden)
      constantProgram false 1)).history = _
  rw [memory_first rule accepted hidden]
  change (advance rule (noop memoryProgram) () hidden
    ⟨memoryProgram, hidden, memoryHistory⟩).history = _
  rw [advance_noop]
  rfl

theorem noop_forces_second_step_leak (rule : BitRule)
    (accepted : rule ([] : BitHistory) memoryUpdate = true) :
    (run rule memoryAttacker (fun _ => ()) (fun _ => false)
      constantProgram false 2).history ≠
    (run rule memoryAttacker (fun _ => ()) (fun _ => true)
      constantProgram false 2).history := by
  intro equal
  rw [memory_second rule accepted false,
    memory_second rule accepted true] at equal
  have heads := (List.cons.inj equal).1
  have contradiction : (false : Bool) = true := congrArg Event.output heads
  cases contradiction

theorem state_valid_eq : Valid stateProgram Eq := by
  intro left right equal input secretLeft secretRight
  subst right
  simp [stateProgram]

theorem state_observationally_equal (state : Bool) :
    ObservationallyEqual stateProgram state state :=
  valid_observationally_equal stateProgram Eq state_valid_eq state state rfl

theorem empty_coreach_state (program : Program Bool Unit Bool Bool)
    (left right : Bool)
    (reachable : CoReach constantProgram false [] program left right) :
    left = false ∧ right = false := by
  rcases reachable with ⟨rule, attacker, publicInput,
    leftSecret, rightSecret, steps,
    leftHistory, rightHistory, _, _, leftState, rightState⟩
  have zeroSteps : steps = 0 := by
    have size := run_history_length rule attacker publicInput leftSecret
      constantProgram false steps
    rw [leftHistory] at size
    exact size.symm
  subst steps
  exact ⟨leftState.symm, rightState.symm⟩

theorem reachable_boundary_accepts :
    Boundary constantProgram false ([] : BitHistory) stateProposal := by
  intro program left right reachable
  rcases empty_coreach_state program left right reachable with ⟨rfl, rfl⟩
  simpa [stateProposal] using state_observationally_equal false

theorem all_relation_valid : Valid constantProgram (fun _ _ => True) := by
  intro left right _ input secretLeft secretRight
  simp [constantProgram]

theorem broad_relation_rejects :
    ¬ TransitionSafe (fun _ _ : Bool => True) stateProgram id := by
  intro safe
  have visible := safe false true trivial [((), false, false)]
  simp [stateProgram, outputs, leftInputs, rightInputs] at visible

theorem certified_broad_relation_rejects
    (version : Version Bool Unit Bool Bool)
    (broad : ∀ left right, version.description.relation left right) :
    decision version stateProposal = false := by
  cases accepted : decision version stateProposal with
  | false => rfl
  | true =>
    have bridge := (version.verifier.sound version.description
      stateProposal.payload accepted).2
    have contradiction := bridge false true (broad false true)
    simp [stateProposal] at contradiction

def rejectingVerifier : Verifier Bool Unit Bool Bool :=
  { check := fun _ _ => false
    sound := by intro old payload accepted; cases accepted }

def broadVersion : Version Bool Unit Bool Bool :=
  { description := { program := constantProgram, relation := fun _ _ => True }
    valid := all_relation_valid
    verifier := rejectingVerifier }

theorem certified_r_is_stricter :
    decision broadVersion stateProposal = false ∧
      Boundary constantProgram false ([] : BitHistory) stateProposal :=
  ⟨certified_broad_relation_rejects broadVersion (by intro left right; trivial),
    reachable_boundary_accepts⟩

end Counterexample

#print axioms upperRule_safe
#print axioms upperRule_visible_safe
#print axioms safe_of_local
#print axioms run_replay
#print axioms safe_iff_local
#print axioms safe_iff_visible_safe
#print axioms visible_safe_iff_local
#print axioms upperRule_dominates_reachable
#print axioms upperRule_dominates_visible_safe
#print axioms extra_accept_has_d1_counterstrategy
#print axioms extra_accept_has_visible_d1_counterstrategy
#print axioms boundary_iff_certificate
#print axioms certified_accept_with_coverage
#print axioms Counterexample.no_pointwise_greatest
#print axioms Counterexample.reachable_boundary_accepts
#print axioms Counterexample.broad_relation_rejects
#print axioms Counterexample.certified_broad_relation_rejects
#print axioms certified_run_bridge
#print axioms certified_run_safe_of_semantic_safe
#print axioms Counterexample.maximal_iff_saturated
#print axioms Counterexample.every_safe_rule_has_maximal_extension
#print axioms saturate_safe
#print axioms Counterexample.noop_forces_second_step_leak
#print axioms Counterexample.certified_r_is_stricter
#print axioms Counterexample.saturate_is_maximal
#print axioms Counterexample.upperRule_accepts_behavior_change

end Kafes.GenelSinir
