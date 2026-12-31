import Std

namespace S1

inductive Action
  | arm
  | probe
  deriving DecidableEq, Repr

structure Event where
  action : Action
  accepted : Bool
  output : Bool
  deriving DecidableEq, Repr

abbrev History := List Event
abbrev Rule := History → Action → Bool
abbrev Strategy := Nat → History → Action

def armed : History → Bool
  | [] => false
  | ⟨.arm, true, _⟩ :: _ => true
  | _ :: history => armed history

def nextEvent (rule : Rule) (history : History) (secret : Bool) (action : Action) : Event :=
  ⟨action, rule history action,
    if action = .probe ∧ rule history action = true ∧ armed history = true
    then secret else false⟩

def run (rule : Rule) (strategy : Strategy) (secret : Bool) : Nat → History
  | 0 => []
  | rounds + 1 =>
      let history := run rule strategy secret rounds
      nextEvent rule history secret (strategy rounds history) :: history

def runStream (rule : Rule) (strategy : Strategy) (secrets : Nat → Bool) : Nat → History
  | 0 => []
  | rounds + 1 =>
      let history := runStream rule strategy secrets rounds
      nextEvent rule history (secrets rounds) (strategy rounds history) :: history

def Safe (rule : Rule) : Prop :=
  ∀ strategy : Strategy, ∀ rounds : Nat,
    run rule strategy false rounds = run rule strategy true rounds

def StreamSafe (rule : Rule) : Prop :=
  ∀ (strategy : Strategy) (leftSecrets rightSecrets : Nat → Bool) (rounds : Nat),
    runStream rule strategy leftSecrets rounds =
    runStream rule strategy rightSecrets rounds

def Reachable (rule : Rule) (history : History) : Prop :=
  ∃ (strategy : Strategy) (rounds : Nat), run rule strategy false rounds = history

def Local (rule : Rule) : Prop :=
  ∀ history : History, Reachable rule history →
    armed history = true → rule history .probe = false

private theorem run_override_before (rule : Rule) (strategy : Strategy)
    (secret : Bool) (stop : Nat) (replacement : Action) :
    ∀ rounds ≤ stop,
      run rule (fun index history =>
        if index = stop then replacement else strategy index history) secret rounds =
      run rule strategy secret rounds := by
  intro rounds
  induction rounds with
  | zero => intro _; rfl
  | succ rounds ih =>
      intro hle
      have hlt : rounds < stop := Nat.lt_of_succ_le hle
      have hneq : rounds ≠ stop := Nat.ne_of_lt hlt
      simp [run, ih (Nat.le_of_lt hlt), hneq]

private theorem nextEvent_false (rule : Rule) (history : History) (action : Action) :
    nextEvent rule history false action = ⟨action, rule history action, false⟩ := by
  simp [nextEvent]

private theorem reachable_next (rule : Rule) (history : History)
    (reachable : Reachable rule history) (action : Action) :
    Reachable rule (nextEvent rule history false action :: history) := by
  rcases reachable with ⟨strategy, rounds, hrun⟩
  let extended : Strategy := fun index past =>
    if index = rounds then action else strategy index past
  have prefixRun : run rule extended false rounds = history := by
    simpa [extended] using
      ((run_override_before rule strategy false rounds action rounds
        (Nat.le_refl rounds)).trans hrun)
  refine ⟨extended, rounds + 1, ?_⟩
  simp [run, prefixRun, extended]

private theorem reachable_tail (rule : Rule) (event : Event) (history : History)
    (reachable : Reachable rule (event :: history)) : Reachable rule history := by
  rcases reachable with ⟨strategy, rounds, hrun⟩
  cases rounds with
  | zero => simp [run] at hrun
  | succ rounds =>
      refine ⟨strategy, rounds, ?_⟩
      have htail := congrArg List.tail hrun
      simpa [run] using htail

private theorem reachable_accepted (rule : Rule) (event : Event) (history : History)
    (reachable : Reachable rule (event :: history)) :
    rule history event.action = event.accepted := by
  rcases reachable with ⟨strategy, rounds, hrun⟩
  cases rounds with
  | zero => simp [run] at hrun
  | succ rounds =>
      have htail : run rule strategy false rounds = history :=
        (List.cons.inj hrun).2
      have hhead : nextEvent rule history false (strategy rounds history) = event := by
        simpa [htail] using (List.cons.inj hrun).1
      have haction : strategy rounds history = event.action := by
        have equality := congrArg Event.action hhead
        simpa [nextEvent] using equality
      have haccepted : rule history (strategy rounds history) = event.accepted := by
        have equality := congrArg Event.accepted hhead
        simpa [nextEvent] using equality
      simpa [haction] using haccepted

private theorem denied_unreachable (rule : Rule) (history : History) (action : Action)
    (denied : rule history action = false) :
    ¬Reachable rule (⟨action, true, false⟩ :: history) := by
  intro reachable
  have accepted := reachable_accepted rule ⟨action, true, false⟩ history reachable
  simp [denied] at accepted

theorem reachable_cons_iff (rule : Rule) (event : Event) (history : History) :
    Reachable rule (event :: history) ↔
    Reachable rule history ∧ event = nextEvent rule history false event.action := by
  constructor
  · rintro ⟨strategy, rounds, hrun⟩
    cases rounds with
    | zero => simp [run] at hrun
    | succ rounds =>
        have htail : run rule strategy false rounds = history :=
          (List.cons.inj hrun).2
        have hhead : nextEvent rule history false (strategy rounds history) = event := by
          simpa [htail] using (List.cons.inj hrun).1
        have haction : strategy rounds history = event.action := by
          have equality := congrArg Event.action hhead
          simpa [nextEvent] using equality
        refine ⟨⟨strategy, rounds, htail⟩, ?_⟩
        simpa [haction] using hhead.symm
  · rintro ⟨reachable, hstep⟩
    rw [hstep]
    exact reachable_next rule history reachable event.action

def conforms (rule : Rule) : History → Bool
  | [] => true
  | event :: history =>
      conforms rule history &&
        decide (event = nextEvent rule history false event.action)

theorem conforms_iff_reachable (rule : Rule) (history : History) :
    conforms rule history = true ↔ Reachable rule history := by
  induction history with
  | nil =>
      constructor
      · intro _
        exact ⟨fun _ _ => .arm, 0, rfl⟩
      · intro _
        rfl
  | cons event history ih =>
      simp [conforms, reachable_cons_iff, ih]

theorem safe_iff_local (rule : Rule) : Safe rule ↔ Local rule := by
  constructor
  · intro hsafe history ⟨strategy, rounds, hrun⟩ hArmed
    cases hdecision : rule history .probe with
    | false => rfl
    | true =>
        let attacker : Strategy := fun index h =>
          if index = rounds then .probe else strategy index h
        have hfalse : run rule attacker false rounds = history := by
          simpa [attacker] using
            ((run_override_before rule strategy false rounds .probe rounds
              (Nat.le_refl rounds)).trans hrun)
        have htrue : run rule attacker true rounds = history := by
          rw [← hsafe attacker rounds]
          exact hfalse
        have hafter := hsafe attacker (rounds + 1)
        simp [run, hfalse, htrue, attacker, nextEvent, hdecision, hArmed] at hafter
  · intro hlocal strategy rounds
    induction rounds with
    | zero => rfl
    | succ rounds ih =>
        let history := run rule strategy false rounds
        have reach : Reachable rule history := ⟨strategy, rounds, rfl⟩
        have sameEvent :
            nextEvent rule history false (strategy rounds history) =
            nextEvent rule history true (strategy rounds history) := by
          cases choice : strategy rounds history with
          | arm =>
              cases hdecision : rule history .arm <;>
                simp [nextEvent, hdecision]
          | probe =>
              cases hArmed : armed history with
              | false =>
                  cases hdecision : rule history .probe <;>
                    simp [nextEvent, hdecision, hArmed]
              | true =>
                  have denied := hlocal history reach hArmed
                  simp [nextEvent, denied]
        change nextEvent rule history false (strategy rounds history) :: history =
          nextEvent rule (run rule strategy true rounds) true
            (strategy rounds (run rule strategy true rounds)) ::
          run rule strategy true rounds
        rw [← ih, sameEvent]

theorem runStream_constant (rule : Rule) (strategy : Strategy) (secret : Bool) :
    ∀ rounds, runStream rule strategy (fun _ => secret) rounds =
      run rule strategy secret rounds := by
  intro rounds
  induction rounds with
  | zero => rfl
  | succ rounds ih => simp [runStream, run, ih]

private theorem nextEvent_secret_eq (rule : Rule) (history : History)
    (leftSecret rightSecret : Bool) (action : Action)
    (hguard : armed history = true → rule history .probe = false) :
    nextEvent rule history leftSecret action =
    nextEvent rule history rightSecret action := by
  cases action with
  | arm => simp [nextEvent]
  | probe =>
      cases hArmed : armed history with
      | false => simp [nextEvent, hArmed]
      | true =>
          have denied := hguard hArmed
          simp [nextEvent, denied]

private theorem stream_eq_false (rule : Rule) (hlocal : Local rule)
    (strategy : Strategy) (secrets : Nat → Bool) :
    ∀ rounds,
      runStream rule strategy secrets rounds = run rule strategy false rounds := by
  intro rounds
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      let history := run rule strategy false rounds
      have reachable : Reachable rule history := ⟨strategy, rounds, rfl⟩
      have sameEvent := nextEvent_secret_eq rule history (secrets rounds) false
        (strategy rounds history) (hlocal history reachable)
      change nextEvent rule (runStream rule strategy secrets rounds) (secrets rounds)
          (strategy rounds (runStream rule strategy secrets rounds)) ::
          runStream rule strategy secrets rounds =
        nextEvent rule history false (strategy rounds history) :: history
      rw [ih]
      exact congrArg (fun event : Event => event :: history) sameEvent

theorem stream_safe_iff_local (rule : Rule) : StreamSafe rule ↔ Local rule := by
  constructor
  · intro safe
    apply (safe_iff_local rule).1
    intro strategy rounds
    have h := safe strategy (fun _ => false) (fun _ => true) rounds
    simpa only [runStream_constant] using h
  · intro hlocal strategy leftSecrets rightSecrets rounds
    exact (stream_eq_false rule hlocal strategy leftSecrets rounds).trans
      (stream_eq_false rule hlocal strategy rightSecrets rounds).symm

theorem safe_iff_stream_safe (rule : Rule) : Safe rule ↔ StreamSafe rule :=
  (safe_iff_local rule).trans (stream_safe_iff_local rule).symm

def permissive (history : History) : Action → Bool
  | .arm => true
  | .probe => !armed history

theorem permissive_safe : Safe permissive :=
  (safe_iff_local permissive).2 (by
    intro history _ hArmed
    simp [permissive, hArmed])

theorem permissive_stream_safe : StreamSafe permissive :=
  (safe_iff_stream_safe permissive).1 permissive_safe

def ReachableLe (left right : Rule) : Prop :=
  ∀ history, Reachable left history →
    ∀ action, left history action = true → right history action = true

theorem permissive_greatest_reachable (rule : Rule) (hsafe : Safe rule) :
    ReachableLe rule permissive := by
  intro history reachable action accepted
  cases action with
  | arm => rfl
  | probe =>
      cases hArmed : armed history with
      | false => simp [permissive, hArmed]
      | true =>
          have denied := ((safe_iff_local rule).1 hsafe) history reachable hArmed
          simp [denied] at accepted

def armOnly : Rule := fun _ action =>
  match action with
  | .arm => true
  | .probe => false

def probeOnly : Rule := fun _ action =>
  match action with
  | .arm => false
  | .probe => true

theorem armOnly_safe : Safe armOnly :=
  (safe_iff_local armOnly).2 (by intro _ _ _; rfl)

private theorem probeOnly_unarmed (strategy : Strategy) (secret : Bool) :
    ∀ rounds, armed (run probeOnly strategy secret rounds) = false := by
  intro rounds
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      cases choice : strategy rounds (run probeOnly strategy secret rounds) with
      | arm => simp [run, nextEvent, probeOnly, choice, armed, ih]
      | probe => simp [run, nextEvent, probeOnly, choice, armed, ih]

theorem probeOnly_safe : Safe probeOnly :=
  (safe_iff_local probeOnly).2 (by
    intro history ⟨strategy, rounds, hrun⟩ hArmed
    have hUnarmed := probeOnly_unarmed strategy false rounds
    rw [hrun] at hUnarmed
    simp [hUnarmed] at hArmed)

def PointwiseLe (left right : Rule) : Prop :=
  ∀ history action, left history action = true → right history action = true

def Saturated (rule : Rule) : Prop :=
  ∀ history, ¬Reachable rule history → ∀ action, rule history action = true

def PointwiseMaximal (rule : Rule) : Prop :=
  Safe rule ∧ ∀ upper : Rule,
    Safe upper → PointwiseLe rule upper → PointwiseLe upper rule

private theorem no_extra_at_common (lower upper : Rule)
    (upperSafe : Safe upper) (included : PointwiseLe lower upper)
    (saturated : Saturated lower) (history : History)
    (upperReach : Reachable upper history) (action : Action)
    (denied : lower history action = false)
    (accepted : upper history action = true) : False := by
  let child : History := ⟨action, true, false⟩ :: history
  have childReach : Reachable upper child := by
    simpa [child, nextEvent_false, accepted] using
      reachable_next upper history upperReach action
  have childUnreach : ¬Reachable lower child :=
    denied_unreachable lower history action denied
  have allowArm : upper child .arm = true :=
    included child .arm (saturated child childUnreach .arm)
  let armedChild : History := ⟨.arm, true, false⟩ :: child
  have armedReach : Reachable upper armedChild := by
    simpa [armedChild, nextEvent_false, allowArm] using
      reachable_next upper child childReach .arm
  have armedUnreach : ¬Reachable lower armedChild := by
    intro reachable
    exact childUnreach (reachable_tail lower ⟨.arm, true, false⟩ child reachable)
  have allowProbe : upper armedChild .probe = true :=
    included armedChild .probe (saturated armedChild armedUnreach .probe)
  have denyProbe : upper armedChild .probe = false :=
    ((safe_iff_local upper).1 upperSafe) armedChild armedReach (by rfl)
  simp [denyProbe] at allowProbe

private theorem same_false_run (lower upper : Rule)
    (upperSafe : Safe upper) (included : PointwiseLe lower upper)
    (saturated : Saturated lower) (strategy : Strategy) :
    ∀ rounds, run lower strategy false rounds = run upper strategy false rounds := by
  intro rounds
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      let history := run lower strategy false rounds
      have upperReach : Reachable upper history := ⟨strategy, rounds, ih.symm⟩
      have sameDecision :
          lower history (strategy rounds history) =
          upper history (strategy rounds history) := by
        cases lowerDecision : lower history (strategy rounds history) with
        | true =>
            have upperDecision := included history (strategy rounds history) lowerDecision
            exact upperDecision.symm
        | false =>
            cases upperDecision : upper history (strategy rounds history) with
            | false => rfl
            | true =>
                exact (no_extra_at_common lower upper upperSafe included saturated
                  history upperReach (strategy rounds history)
                  lowerDecision upperDecision).elim
      have sameEvent : nextEvent lower history false (strategy rounds history) =
          nextEvent upper history false (strategy rounds history) := by
        simp [nextEvent_false, sameDecision]
      change nextEvent lower history false (strategy rounds history) :: history =
        nextEvent upper (run upper strategy false rounds) false
          (strategy rounds (run upper strategy false rounds)) ::
        run upper strategy false rounds
      rw [← ih]
      exact congrArg (fun event : Event => event :: history) sameEvent

private def enableAt (rule : Rule) (target : History) (candidate : Action) : Rule :=
  fun history action =>
    if history = target ∧ action = candidate then true else rule history action

private theorem enableAt_preserves (rule : Rule) (safe : Safe rule)
    (target : History) (unreachable : ¬Reachable rule target) (candidate : Action)
    (strategy : Strategy) (secret : Bool) :
    ∀ rounds,
      run (enableAt rule target candidate) strategy secret rounds =
      run rule strategy secret rounds := by
  intro rounds
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      have different : run rule strategy secret rounds ≠ target := by
        intro equality
        apply unreachable
        refine ⟨strategy, rounds, ?_⟩
        cases secret with
        | false => exact equality
        | true => exact (safe strategy rounds).trans equality
      simp [run, ih, nextEvent, enableAt, different]

private theorem enableAt_safe (rule : Rule) (safe : Safe rule)
    (target : History) (unreachable : ¬Reachable rule target) (candidate : Action) :
    Safe (enableAt rule target candidate) := by
  intro strategy rounds
  calc
    run (enableAt rule target candidate) strategy false rounds =
        run rule strategy false rounds :=
      enableAt_preserves rule safe target unreachable candidate strategy false rounds
    _ = run rule strategy true rounds := safe strategy rounds
    _ = run (enableAt rule target candidate) strategy true rounds :=
      (enableAt_preserves rule safe target unreachable candidate strategy true rounds).symm

private theorem enableAt_includes (rule : Rule) (target : History) (candidate : Action) :
    PointwiseLe rule (enableAt rule target candidate) := by
  intro history action allowed
  unfold enableAt
  split
  · rfl
  · exact allowed

theorem pointwise_maximal_iff (rule : Rule) :
    PointwiseMaximal rule ↔ Safe rule ∧ Saturated rule := by
  constructor
  · intro maximal
    refine ⟨maximal.1, ?_⟩
    intro history unreachable action
    let upper := enableAt rule history action
    have upperSafe : Safe upper :=
      enableAt_safe rule maximal.1 history unreachable action
    have included : PointwiseLe rule upper := enableAt_includes rule history action
    exact maximal.2 upper upperSafe included history action (by simp [upper, enableAt])
  · rintro ⟨safe, saturated⟩
    refine ⟨safe, ?_⟩
    intro upper upperSafe included history action accepted
    cases lowerDecision : rule history action with
    | true => rfl
    | false =>
        have lowerReach : Reachable rule history := by
          by_cases reachable : Reachable rule history
          · exact reachable
          · have allowed := saturated history reachable action
            simp [lowerDecision] at allowed
        rcases lowerReach with ⟨strategy, rounds, hrun⟩
        have same := same_false_run rule upper upperSafe included saturated strategy rounds
        have upperReach : Reachable upper history := by
          refine ⟨strategy, rounds, ?_⟩
          rw [← same]
          exact hrun
        exact (no_extra_at_common rule upper upperSafe included saturated
          history upperReach action lowerDecision accepted).elim

def saturate (rule : Rule) : Rule := fun history action =>
  if conforms rule history then rule history action else true

theorem saturate_includes (rule : Rule) : PointwiseLe rule (saturate rule) := by
  intro history action allowed
  unfold saturate
  split
  · exact allowed
  · rfl

theorem saturate_preserves (rule : Rule) (safe : Safe rule)
    (strategy : Strategy) (secret : Bool) :
    ∀ rounds, run (saturate rule) strategy secret rounds =
      run rule strategy secret rounds := by
  intro rounds
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      have reachable : Reachable rule (run rule strategy secret rounds) := by
        refine ⟨strategy, rounds, ?_⟩
        cases secret with
        | false => rfl
        | true => exact safe strategy rounds
      have valid : conforms rule (run rule strategy secret rounds) = true :=
        (conforms_iff_reachable rule _).2 reachable
      simp [run, ih, nextEvent, saturate, valid]

theorem saturate_safe (rule : Rule) (safe : Safe rule) : Safe (saturate rule) := by
  intro strategy rounds
  calc
    run (saturate rule) strategy false rounds = run rule strategy false rounds :=
      saturate_preserves rule safe strategy false rounds
    _ = run rule strategy true rounds := safe strategy rounds
    _ = run (saturate rule) strategy true rounds :=
      (saturate_preserves rule safe strategy true rounds).symm

theorem saturate_saturated (rule : Rule) (safe : Safe rule) :
    Saturated (saturate rule) := by
  intro history unreachable action
  have lowerUnreachable : ¬Reachable rule history := by
    intro reachable
    rcases reachable with ⟨strategy, rounds, hrun⟩
    apply unreachable
    refine ⟨strategy, rounds, ?_⟩
    rw [saturate_preserves rule safe strategy false rounds]
    exact hrun
  have invalid : conforms rule history = false := by
    cases value : conforms rule history with
    | false => rfl
    | true =>
        exact (lowerUnreachable ((conforms_iff_reachable rule history).1 value)).elim
  simp [saturate, invalid]

theorem saturate_maximal (rule : Rule) (safe : Safe rule) :
    PointwiseMaximal (saturate rule) :=
  (pointwise_maximal_iff (saturate rule)).2
    ⟨saturate_safe rule safe, saturate_saturated rule safe⟩

theorem pointwise_maximal_iff_fixed (rule : Rule) :
    PointwiseMaximal rule ↔ Safe rule ∧ saturate rule = rule := by
  constructor
  · intro maximal
    have saturated := (pointwise_maximal_iff rule).1 maximal |>.2
    refine ⟨maximal.1, ?_⟩
    funext history action
    cases valid : conforms rule history with
    | true => simp [saturate, valid]
    | false =>
        have unreachable : ¬Reachable rule history := by
          intro reachable
          have conforming := (conforms_iff_reachable rule history).2 reachable
          simp [valid] at conforming
        have accepted := saturated history unreachable action
        simp [saturate, valid, accepted]
  · rintro ⟨safe, fixed⟩
    have saturated := saturate_saturated rule safe
    rw [fixed] at saturated
    exact (pointwise_maximal_iff rule).2 ⟨safe, saturated⟩

theorem saturate_idempotent (rule : Rule) (safe : Safe rule) :
    saturate (saturate rule) = saturate rule :=
  (pointwise_maximal_iff_fixed (saturate rule)).1 (saturate_maximal rule safe) |>.2

def twoStepAttack : Strategy := fun rounds _ =>
  if rounds = 0 then .arm else .probe

theorem leak_if_accepts_both (rule : Rule)
    (hArm : ∀ history, rule history .arm = true)
    (hProbe : ∀ history, rule history .probe = true) :
    ¬Safe rule := by
  intro hsafe
  have leak := hsafe twoStepAttack 2
  simp [run, twoStepAttack, nextEvent, armed, hArm, hProbe] at leak

theorem no_greatest_pointwise :
    ¬∃ largest : Rule, Safe largest ∧
      ∀ rule : Rule, Safe rule → PointwiseLe rule largest := by
  rintro ⟨largest, safe, greatest⟩
  have hArm : ∀ history, largest history .arm = true := by
    intro history
    exact greatest armOnly armOnly_safe history .arm (by rfl)
  have hProbe : ∀ history, largest history .probe = true := by
    intro history
    exact greatest probeOnly probeOnly_safe history .probe (by rfl)
  exact (leak_if_accepts_both largest hArm hProbe) safe

theorem no_greatest_stream_pointwise :
    ¬∃ largest : Rule, StreamSafe largest ∧
      ∀ rule : Rule, StreamSafe rule → PointwiseLe rule largest := by
  rintro ⟨largest, safe, greatest⟩
  apply no_greatest_pointwise
  refine ⟨largest, (safe_iff_stream_safe largest).2 safe, ?_⟩
  intro rule ruleSafe
  exact greatest rule ((safe_iff_stream_safe rule).1 ruleSafe)

theorem two_distinct_maximal :
    PointwiseMaximal (saturate permissive) ∧
    PointwiseMaximal (saturate probeOnly) ∧
    saturate permissive ≠ saturate probeOnly := by
  refine ⟨saturate_maximal permissive permissive_safe,
    saturate_maximal probeOnly probeOnly_safe, ?_⟩
  intro equal
  have atEmpty := congrArg (fun rule : Rule => rule [] .arm) equal
  simp [saturate, conforms, permissive, probeOnly] at atEmpty

def secretAware (secret : Bool) : Strategy := fun _ _ =>
  if secret then .probe else .arm

theorem d2_is_not_d1 :
    runStream permissive (secretAware false) (fun _ => false) 1 ≠
    runStream permissive (secretAware true) (fun _ => true) 1 := by
  decide

#print axioms safe_iff_local
#print axioms stream_safe_iff_local
#print axioms safe_iff_stream_safe
#print axioms conforms_iff_reachable
#print axioms permissive_stream_safe
#print axioms permissive_safe
#print axioms permissive_greatest_reachable
#print axioms pointwise_maximal_iff
#print axioms pointwise_maximal_iff_fixed
#print axioms saturate_preserves
#print axioms saturate_maximal
#print axioms saturate_idempotent
#print axioms two_distinct_maximal
#print axioms no_greatest_pointwise
#print axioms no_greatest_stream_pointwise
#print axioms d2_is_not_d1

end S1
