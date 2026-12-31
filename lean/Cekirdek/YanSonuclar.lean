import Std

namespace YanSonuclar

universe u v w

structure Machine (Open : Type u) (Hidden : Type v) (Visible : Type w) where
  State : Type
  step : State → Open → Hidden → State × Visible
  rel : State → State → Prop

def Safe {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) : Prop :=
  ∀ (left right : machine.State) (input : Open) (secretLeft secretRight : Hidden),
    machine.rel left right →
    (machine.step left input secretLeft).2 = (machine.step right input secretRight).2 ∧
    machine.rel (machine.step left input secretLeft).1
      (machine.step right input secretRight).1

structure Candidate {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) where
  next : Machine Open Hidden Visible
  migrate : machine.State → next.State

def Valid {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) (candidate : Candidate machine) : Prop :=
  Safe candidate.next ∧
    ∀ (left right : machine.State), machine.rel left right →
      candidate.next.rel (candidate.migrate left) (candidate.migrate right)

abbrev Checker (Open : Type u) (Hidden : Type v) (Visible : Type w) :=
  (machine : Machine Open Hidden Visible) → Candidate machine → Bool

def CheckerSound {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (checker : Checker Open Hidden Visible) : Prop :=
  ∀ (machine : Machine Open Hidden Visible) (candidate : Candidate machine),
    checker machine candidate = true → Valid machine candidate

structure Public (Open : Type u) (Hidden : Type v) (Visible : Type w) where
  machine : Machine Open Hidden Visible
  isSafe : Safe machine
  checker : Checker Open Hidden Visible
  checkerSound : CheckerSound checker

inductive Event (Visible : Type w) where
  | output : Visible → Event Visible
  | accepted : Event Visible
  | rejected : Event Visible

inductive Action {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) where
  | program (input : Open) : Action machine
  | update (candidate : Candidate machine)
      (replacement : Checker Open Hidden Visible)
      (proof : CheckerSound replacement) : Action machine

structure Execution (Open : Type u) (Hidden : Type v) (Visible : Type w) where
  system : Public Open Hidden Visible
  state : system.machine.State
  trace : List (Event Visible)

def oneTurn {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (execution : Execution Open Hidden Visible)
    (action : Action execution.system.machine) (secret : Hidden) :
    Execution Open Hidden Visible :=
  match action with
  | .program input =>
      let result := execution.system.machine.step execution.state input secret
      ⟨execution.system, result.1, execution.trace ++ [.output result.2]⟩
  | .update candidate replacement proof =>
      if accepted : execution.system.checker execution.system.machine candidate = true then
        let isValid := execution.system.checkerSound execution.system.machine candidate accepted
        ⟨⟨candidate.next, isValid.1, replacement, proof⟩,
          candidate.migrate execution.state, execution.trace ++ [.accepted]⟩
      else
        ⟨execution.system, execution.state, execution.trace ++ [.rejected]⟩

theorem oneTurn_related {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (system : Public Open Hidden Visible)
    (left right : system.machine.State) (trace : List (Event Visible))
    (related : system.machine.rel left right)
    (action : Action system.machine) (secretLeft secretRight : Hidden) :
    ∃ (next : Public Open Hidden Visible) (left' right' : next.machine.State)
      (event : Event Visible),
      oneTurn ⟨system, left, trace⟩ action secretLeft =
        ⟨next, left', trace ++ [event]⟩ ∧
      oneTurn ⟨system, right, trace⟩ action secretRight =
        ⟨next, right', trace ++ [event]⟩ ∧
      next.machine.rel left' right' := by
  cases action with
  | program input =>
      obtain ⟨sameOutput, stillRelated⟩ :=
        system.isSafe left right input secretLeft secretRight related
      refine ⟨system, (system.machine.step left input secretLeft).1,
        (system.machine.step right input secretRight).1,
        .output (system.machine.step left input secretLeft).2,
        rfl, ?_, stillRelated⟩
      simp [oneTurn, sameOutput]
  | update candidate replacement proof =>
      by_cases accepted : system.checker system.machine candidate = true
      · let isValid := system.checkerSound system.machine candidate accepted
        let next : Public Open Hidden Visible :=
          ⟨candidate.next, isValid.1, replacement, proof⟩
        have stillRelated : next.machine.rel (candidate.migrate left)
            (candidate.migrate right) := isValid.2 left right related
        refine ⟨next, candidate.migrate left, candidate.migrate right,
          .accepted, ?_, ?_, stillRelated⟩
        · simp [oneTurn, accepted, next]
        · simp [oneTurn, accepted, next]
      · refine ⟨system, left, right, .rejected, ?_, ?_, related⟩
        · simp [oneTurn, accepted]
        · simp [oneTurn, accepted]

def runFrom {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (strategy : (system : Public Open Hidden Visible) →
      List (Event Visible) → Action system.machine)
    (secrets : Nat → Hidden) : Nat → Nat → Execution Open Hidden Visible →
      Execution Open Hidden Visible
  | 0, _, execution => execution
  | turns + 1, time, execution =>
      runFrom strategy secrets turns (time + 1)
        (oneTurn execution (strategy execution.system execution.trace) (secrets time))

theorem runFrom_related {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (strategy : (system : Public Open Hidden Visible) →
      List (Event Visible) → Action system.machine)
    (secretsLeft secretsRight : Nat → Hidden)
    (turns time : Nat) (system : Public Open Hidden Visible)
    (left right : system.machine.State) (trace : List (Event Visible))
    (related : system.machine.rel left right) :
    ∃ (next : Public Open Hidden Visible) (left' right' : next.machine.State)
      (newTrace : List (Event Visible)),
      runFrom strategy secretsLeft turns time ⟨system, left, trace⟩ =
        ⟨next, left', newTrace⟩ ∧
      runFrom strategy secretsRight turns time ⟨system, right, trace⟩ =
        ⟨next, right', newTrace⟩ ∧
      next.machine.rel left' right' := by
  induction turns generalizing time system left right trace with
  | zero => exact ⟨system, left, right, trace, rfl, rfl, related⟩
  | succ remaining ih =>
      obtain ⟨next, left', right', event, oneLeft, oneRight, stillRelated⟩ :=
        oneTurn_related system left right trace related (strategy system trace)
          (secretsLeft time) (secretsRight time)
      simpa [runFrom, oneLeft, oneRight] using
        ih (time + 1) next left' right' (trace ++ [event]) stillRelated

theorem d1_checker_replacement_safe {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (system : Public Open Hidden Visible)
    (left right : system.machine.State) (related : system.machine.rel left right)
    (strategy : (current : Public Open Hidden Visible) →
      List (Event Visible) → Action current.machine)
    (secretsLeft secretsRight : Nat → Hidden) (turns : Nat) :
    (runFrom strategy secretsLeft turns 0 ⟨system, left, []⟩).trace =
      (runFrom strategy secretsRight turns 0 ⟨system, right, []⟩).trace := by
  obtain ⟨next, left', right', newTrace, leftResult, rightResult, _⟩ :=
    runFrom_related strategy secretsLeft secretsRight turns 0
      system left right [] related
  rw [leftResult, rightResult]

def outputTrace {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) :
    machine.State → List Open → (Nat → Hidden) → List Visible
  | _, [], _ => []
  | state, input :: remaining, secrets =>
      let result := machine.step state input (secrets 0)
      result.2 :: outputTrace machine result.1 remaining (fun time => secrets (time + 1))

def FutureEq {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) (left right : machine.State) : Prop :=
  ∀ (inputs : List Open) (secretsLeft secretsRight : Nat → Hidden),
    outputTrace machine left inputs secretsLeft =
      outputTrace machine right inputs secretsRight

theorem outputTrace_relabel {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible)
    (relation : machine.State → machine.State → Prop) (state : machine.State)
    (inputs : List Open) (secrets : Nat → Hidden) :
    outputTrace {machine with rel := relation} state inputs secrets =
      outputTrace machine state inputs secrets := by
  induction inputs generalizing state secrets with
  | nil => rfl
  | cons input remaining inductionHypothesis =>
      change (machine.step state input (secrets 0)).2 ::
          outputTrace {machine with rel := relation}
            (machine.step state input (secrets 0)).1 remaining
            (fun time => secrets (time + 1)) =
        (machine.step state input (secrets 0)).2 ::
          outputTrace machine (machine.step state input (secrets 0)).1 remaining
            (fun time => secrets (time + 1))
      exact congrArg (List.cons (machine.step state input (secrets 0)).2)
        (inductionHypothesis (machine.step state input (secrets 0)).1
          (fun time => secrets (time + 1)))

theorem futureEq_step {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible)
    (left right : machine.State) (sameFuture : FutureEq machine left right)
    (input : Open) (secretLeft secretRight : Hidden) :
    (machine.step left input secretLeft).2 = (machine.step right input secretRight).2 ∧
    FutureEq machine (machine.step left input secretLeft).1
      (machine.step right input secretRight).1 := by
  constructor
  · have firstOutputs := sameFuture [input] (fun _ => secretLeft) (fun _ => secretRight)
    have sameHeads : (machine.step left input secretLeft).2 :: [] =
        (machine.step right input secretRight).2 :: [] := by
      simpa only [outputTrace] using firstOutputs
    exact (List.cons.inj sameHeads).1
  · intro remaining remainingLeft remainingRight
    let allLeft : Nat → Hidden :=
      fun time => match time with
      | 0 => secretLeft
      | successor + 1 => remainingLeft successor
    let allRight : Nat → Hidden :=
      fun time => match time with
      | 0 => secretRight
      | successor + 1 => remainingRight successor
    have sameTraces := sameFuture (input :: remaining) allLeft allRight
    have sameTails :
        (machine.step left input secretLeft).2 ::
          outputTrace machine (machine.step left input secretLeft).1 remaining remainingLeft =
        (machine.step right input secretRight).2 ::
          outputTrace machine (machine.step right input secretRight).1 remaining remainingRight := by
      simpa only [outputTrace, allLeft, allRight] using sameTraces
    exact (List.cons.inj sameTails).2

def canonicalMachine {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) : Machine Open Hidden Visible :=
  { machine with rel := FutureEq machine }

theorem canonicalMachineSafe {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) : Safe (canonicalMachine machine) := by
  intro left right input secretLeft secretRight sameFuture
  exact futureEq_step machine left right sameFuture input secretLeft secretRight

theorem safe_implies_futureEq {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) (isSafe : Safe machine)
    (left right : machine.State) (related : machine.rel left right) :
    FutureEq machine left right := by
  intro inputs
  induction inputs generalizing left right with
  | nil => intro secretsLeft secretsRight; rfl
  | cons input remaining inductionHypothesis =>
      intro secretsLeft secretsRight
      obtain ⟨sameOutput, nextRelated⟩ :=
        isSafe left right input (secretsLeft 0) (secretsRight 0) related
      simp only [outputTrace]
      rw [sameOutput]
      exact congrArg (List.cons (machine.step right input (secretsRight 0)).2)
        (inductionHypothesis (machine.step left input (secretsLeft 0)).1
          (machine.step right input (secretsRight 0)).1 nextRelated
          (fun time => secretsLeft (time + 1))
          (fun time => secretsRight (time + 1)))

def SemanticTransition {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) (candidate : Candidate machine) : Prop :=
  ∀ (left right : machine.State), machine.rel left right →
    FutureEq candidate.next (candidate.migrate left) (candidate.migrate right)

theorem semantic_transition_iff_certificate {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (machine : Machine Open Hidden Visible)
    (candidate : Candidate machine) :
    SemanticTransition machine candidate ↔
      ∃ (certificate : candidate.next.State → candidate.next.State → Prop),
        Safe {candidate.next with rel := certificate} ∧
        ∀ (left right : machine.State), machine.rel left right →
          certificate (candidate.migrate left) (candidate.migrate right) := by
  constructor
  · intro semantic
    exact ⟨FutureEq candidate.next, canonicalMachineSafe candidate.next, semantic⟩
  · rintro ⟨certificate, isSafe, preserved⟩ left right related
    intro inputs secretsLeft secretsRight
    have equalTraces := (safe_implies_futureEq
      {candidate.next with rel := certificate} isSafe
      (candidate.migrate left) (candidate.migrate right)
      (preserved left right related)) inputs secretsLeft secretsRight
    simpa only [outputTrace_relabel] using equalTraces

theorem valid_implies_semantic_transition {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (machine : Machine Open Hidden Visible)
    (candidate : Candidate machine) (valid : Valid machine candidate) :
    SemanticTransition machine candidate := by
  intro left right related
  exact safe_implies_futureEq candidate.next valid.1
    (candidate.migrate left) (candidate.migrate right) (valid.2 left right related)

def composeCandidates {Open : Type u} {Hidden : Type v} {Visible : Type w}
    {machine : Machine Open Hidden Visible} (first : Candidate machine)
    (second : Candidate first.next) : Candidate machine :=
  ⟨second.next, fun state => second.migrate (first.migrate state)⟩

theorem valid_updates_compose {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) (first : Candidate machine)
    (second : Candidate first.next) (firstValid : Valid machine first)
    (secondValid : Valid first.next second) :
    Valid machine (composeCandidates first second) := by
  constructor
  · exact secondValid.1
  · intro left right related
    exact secondValid.2 (first.migrate left) (first.migrate right)
      (firstValid.2 left right related)

def PreservesFutureEq {Open : Type u} {Hidden : Type v} {Visible : Type w}
    (machine : Machine Open Hidden Visible) (candidate : Candidate machine) : Prop :=
  ∀ (left right : machine.State), FutureEq machine left right →
    FutureEq candidate.next (candidate.migrate left) (candidate.migrate right)

theorem semantic_updates_compose {Open : Type u} {Hidden : Type v}
    {Visible : Type w} (machine : Machine Open Hidden Visible)
    (first : Candidate machine) (second : Candidate first.next)
    (firstPreserves : PreservesFutureEq machine first)
    (secondPreserves : PreservesFutureEq first.next second) :
    PreservesFutureEq machine (composeCandidates first second) := by
  intro left right sameFuture
  exact secondPreserves (first.migrate left) (first.migrate right)
    (firstPreserves left right sameFuture)

def broadSource : Machine Unit Bool Nat where
  State := Bool
  step := fun state _ _ => (state, 0)
  rel := fun _ _ => True

def narrowTarget : Machine Unit Bool Nat where
  State := Bool
  step := fun state _ _ => (state, 1)
  rel := Eq

def narrowCandidate : Candidate broadSource where
  next := narrowTarget
  migrate := id

theorem broadSourceSafe : Safe broadSource := by
  intro left right input secretLeft secretRight related
  exact ⟨rfl, trivial⟩

theorem narrowTargetSafe : Safe narrowTarget := by
  intro left right input secretLeft secretRight related
  cases related
  exact ⟨rfl, rfl⟩

theorem narrowCandidateSemanticallySafe : SemanticTransition broadSource narrowCandidate := by
  intro left right related inputs
  induction inputs generalizing left right with
  | nil => intro secretsLeft secretsRight; rfl
  | cons input remaining inductionHypothesis =>
      intro secretsLeft secretsRight
      change 1 :: outputTrace narrowTarget left remaining
          (fun time => secretsLeft (time + 1)) =
        1 :: outputTrace narrowTarget right remaining
          (fun time => secretsRight (time + 1))
      exact congrArg (List.cons 1)
        (inductionHypothesis left right related
          (fun time => secretsLeft (time + 1))
          (fun time => secretsRight (time + 1)))

theorem narrowCandidateNotValid : ¬ Valid broadSource narrowCandidate := by
  intro claim
  have falseEqualsTrue := claim.2 false true trivial
  cases falseEqualsTrue

theorem semantic_safety_does_not_require_chosen_relation :
    Safe broadSource ∧ Safe narrowTarget ∧
    SemanticTransition broadSource narrowCandidate ∧
    ¬ Valid broadSource narrowCandidate :=
  ⟨broadSourceSafe, narrowTargetSafe, narrowCandidateSemanticallySafe,
    narrowCandidateNotValid⟩

def secretSaving : Machine Unit Bool Nat where
  State := Bool
  step := fun _ _ secret => (secret, 0)
  rel := fun _ _ => True

theorem secretSavingSafe : Safe secretSaving := by
  intro left right input secretLeft secretRight related
  exact ⟨rfl, trivial⟩

def delayedLeak : Machine Unit Bool Nat where
  State := Bool × Bool
  step := fun state _ _ =>
    ((state.1, true), if state.2 && state.1 then 1 else 0)
  rel := Eq

theorem delayedLeakSafe : Safe delayedLeak := by
  intro left right input secretLeft secretRight related
  cases related
  exact ⟨rfl, rfl⟩

def delayedCandidate : Candidate secretSaving where
  next := delayedLeak
  migrate := fun state => (state, false)

theorem delayedLeak_first_output_equal :
    (delayedLeak.step (delayedCandidate.migrate false) () false).2 =
      (delayedLeak.step (delayedCandidate.migrate true) () true).2 := rfl

theorem delayedLeak_second_output_differs :
    outputTrace delayedLeak (delayedCandidate.migrate false) [(), ()]
      (fun _ => false) ≠
    outputTrace delayedLeak (delayedCandidate.migrate true) [(), ()]
      (fun _ => true) := by
  simp [outputTrace, delayedCandidate, delayedLeak]

theorem one_step_agreement_is_not_transition_safety :
    Safe secretSaving ∧ Safe delayedLeak ∧
    (secretSaving.step false () false).1 = false ∧
    (secretSaving.step false () true).1 = true ∧
    ¬ SemanticTransition secretSaving delayedCandidate := by
  refine ⟨secretSavingSafe, delayedLeakSafe, rfl, rfl, ?_⟩
  intro semantic
  exact delayedLeak_second_output_differs
    (semantic false true trivial [(), ()] (fun _ => false) (fun _ => true))

def trustAll : Checker Unit Bool Nat := fun _ _ => true

theorem trustAll_not_sound : ¬ CheckerSound trustAll := by
  intro claimed
  have migrated := (claimed secretSaving delayedCandidate rfl).2 false true trivial
  cases migrated

inductive RequestTrace (alphabet : Nat) : Nat → Type where
  | nil : RequestTrace alphabet 0
  | cons {turns : Nat} (request : Fin alphabet)
      (tail : RequestTrace alphabet turns) : RequestTrace alphabet (turns + 1)

def appendRequest (alphabet turns : Nat) (historyCode : Fin (alphabet ^ turns))
    (request : Fin alphabet) : Fin (alphabet ^ (turns + 1)) :=
  ⟨historyCode.val * alphabet + request.val, by
    have nextBound : historyCode.val + 1 ≤ alphabet ^ turns :=
      Nat.succ_le_iff.mpr historyCode.isLt
    calc
      historyCode.val * alphabet + request.val < (historyCode.val + 1) * alphabet := by
        simp [Nat.succ_mul, Nat.add_comm]
      _ ≤ (alphabet ^ turns) * alphabet := Nat.mul_le_mul_right alphabet nextBound
      _ = alphabet ^ (turns + 1) := (Nat.pow_succ alphabet turns).symm⟩

theorem appendRequest_quotient (alphabet turns : Nat) (positive : 0 < alphabet)
    (historyCode : Fin (alphabet ^ turns)) (request : Fin alphabet) :
    (appendRequest alphabet turns historyCode request).val / alphabet = historyCode.val := by
  change (historyCode.val * alphabet + request.val) / alphabet = historyCode.val
  rw [Nat.mul_comm historyCode.val alphabet, Nat.mul_add_div positive]
  simp [Nat.div_eq_of_lt request.isLt]

theorem appendRequest_remainder (alphabet turns : Nat)
    (historyCode : Fin (alphabet ^ turns)) (request : Fin alphabet) :
    (appendRequest alphabet turns historyCode request).val % alphabet = request.val := by
  change (historyCode.val * alphabet + request.val) % alphabet = request.val
  rw [Nat.mul_add_mod']
  exact Nat.mod_eq_of_lt request.isLt

theorem appendRequest_injective (alphabet turns : Nat) (positive : 0 < alphabet)
    (prefixLeft prefixRight : Fin (alphabet ^ turns))
    (requestLeft requestRight : Fin alphabet)
    (equal : appendRequest alphabet turns prefixLeft requestLeft =
      appendRequest alphabet turns prefixRight requestRight) :
    prefixLeft = prefixRight ∧ requestLeft = requestRight := by
  have quotients := congrArg (fun value : Nat => value / alphabet) (congrArg Fin.val equal)
  have remainders := congrArg (fun value : Nat => value % alphabet) (congrArg Fin.val equal)
  rw [appendRequest_quotient alphabet turns positive prefixLeft requestLeft,
    appendRequest_quotient alphabet turns positive prefixRight requestRight] at quotients
  rw [appendRequest_remainder alphabet turns prefixLeft requestLeft,
    appendRequest_remainder alphabet turns prefixRight requestRight] at remainders
  exact ⟨Fin.ext quotients, Fin.ext remainders⟩

def traceCode (alphabet : Nat) (positive : 0 < alphabet) :
    (turns : Nat) → RequestTrace alphabet turns → Fin (alphabet ^ turns)
  | 0, .nil => ⟨0, by simp⟩
  | turns + 1, .cons request tail =>
      appendRequest alphabet turns (traceCode alphabet positive turns tail) request

theorem traceCode_injective (alphabet : Nat) (positive : 0 < alphabet) (turns : Nat) :
    Function.Injective (traceCode alphabet positive turns) := by
  intro left right equal
  induction turns with
  | zero => cases left; cases right; rfl
  | succ remaining inductionHypothesis =>
      cases left with
      | cons requestLeft tailLeft =>
          cases right with
          | cons requestRight tailRight =>
              obtain ⟨tailsEqual, requestsEqual⟩ :=
                appendRequest_injective alphabet remaining positive
                  (traceCode alphabet positive remaining tailLeft)
                  (traceCode alphabet positive remaining tailRight)
                  requestLeft requestRight equal
              have tailsSame := inductionHypothesis tailsEqual
              cases tailsSame
              cases requestsEqual
              rfl

theorem finite_code_bound {messages capacity : Nat}
    (encode : Fin messages → Fin capacity) (injective : Function.Injective encode) :
    messages ≤ capacity := by
  have noDuplicates : ((List.finRange messages).map encode).Nodup :=
    (List.nodup_finRange messages).map encode
      (fun _ _ different same => different (injective same))
  have subset : ((List.finRange messages).map encode) ⊆ List.finRange capacity := by
    intro value _
    exact List.mem_finRange value
  have result := noDuplicates.length_le_of_subset subset
  simpa only [List.length_map, List.length_finRange] using result

theorem d2_request_upper_bound (bits turns : Nat) {messages : Nat}
    (requests : Fin messages → RequestTrace (2 ^ bits) turns)
    (distinguishable : Function.Injective requests) :
    messages ≤ 2 ^ (bits * turns) := by
  have positive : 0 < 2 ^ bits := Nat.pow_pos (by decide)
  have bound := finite_code_bound (fun secret =>
    traceCode (2 ^ bits) positive turns (requests secret))
    (fun _ _ same => distinguishable ((traceCode_injective (2 ^ bits)
      positive turns) same))
  simpa only [Nat.pow_mul] using bound

def latestRequest (alphabet turns : Nat) (positive : 0 < alphabet)
    (code : Fin (alphabet ^ (turns + 1))) : Fin alphabet :=
  ⟨code.val % alphabet, Nat.mod_lt _ positive⟩

def earlierCode (alphabet turns : Nat) (positive : 0 < alphabet)
    (code : Fin (alphabet ^ (turns + 1))) : Fin (alphabet ^ turns) :=
  ⟨code.val / alphabet, by
    apply (Nat.div_lt_iff_lt_mul positive).2
    simpa only [Nat.pow_succ] using code.isLt⟩

def traceDecode (alphabet : Nat) (positive : 0 < alphabet) :
    (turns : Nat) → Fin (alphabet ^ turns) → RequestTrace alphabet turns
  | 0, _ => .nil
  | turns + 1, code =>
      .cons (latestRequest alphabet turns positive code)
        (traceDecode alphabet positive turns (earlierCode alphabet turns positive code))

theorem traceCode_decode (alphabet : Nat) (positive : 0 < alphabet)
    (turns : Nat) (code : Fin (alphabet ^ turns)) :
    traceCode alphabet positive turns (traceDecode alphabet positive turns code) = code := by
  induction turns with
  | zero =>
      apply Fin.ext
      have withinOne : code.val < 1 := by simpa using code.isLt
      simp [traceCode, traceDecode]
      omega
  | succ remaining inductionHypothesis =>
      apply Fin.ext
      change (appendRequest alphabet remaining
        (traceCode alphabet positive remaining
          (traceDecode alphabet positive remaining
            (earlierCode alphabet remaining positive code)))
        (latestRequest alphabet remaining positive code)).val = code.val
      rw [inductionHypothesis (earlierCode alphabet remaining positive code)]
      change code.val / alphabet * alphabet + code.val % alphabet = code.val
      exact Nat.div_add_mod' code.val alphabet

theorem traceDecode_injective (alphabet : Nat) (positive : 0 < alphabet)
    (turns : Nat) : Function.Injective (traceDecode alphabet positive turns) := by
  intro left right equal
  have sameCodes := congrArg (traceCode alphabet positive turns) equal
  simpa only [traceCode_decode] using sameCodes

def fullCapacityRequests (bits turns : Nat) :
    Fin (2 ^ (bits * turns)) → RequestTrace (2 ^ bits) turns :=
  fun message => traceDecode (2 ^ bits) (Nat.pow_pos (by decide)) turns
    (Fin.cast (Nat.pow_mul 2 bits turns) message)

theorem d2_request_bound_is_tight (bits turns : Nat) :
    Function.Injective (fullCapacityRequests bits turns) := by
  intro left right sameRequests
  unfold fullCapacityRequests at sameRequests
  have sameCodes := (traceDecode_injective (2 ^ bits)
    (Nat.pow_pos (by decide)) turns) sameRequests
  apply Fin.ext
  simpa only [Fin.val_cast] using congrArg Fin.val sameCodes

def d2AcceptedTrace (bits : Nat) :
    (turns : Nat) → Nat → RequestTrace (2 ^ bits) turns → List (Event Nat)
  | 0, _, .nil => []
  | turns + 1, generation, .cons choice tail =>
      let nextGeneration := generation + choice.val + 1
      .accepted :: .output nextGeneration ::
        d2AcceptedTrace bits turns nextGeneration tail

theorem d2AcceptedTrace_injective (bits turns generation : Nat) :
    Function.Injective (d2AcceptedTrace bits turns generation) := by
  intro left right equal
  induction turns generalizing generation with
  | zero => cases left; cases right; rfl
  | succ remaining inductionHypothesis =>
      cases left with
      | cons requestLeft tailLeft =>
          cases right with
          | cons requestRight tailRight =>
              have outputsAndTails := (List.cons.inj equal).2
              have outputEqual : generation + requestLeft.val + 1 =
                  generation + requestRight.val + 1 :=
                Event.output.inj (List.cons.inj outputsAndTails).1
              have requestsEqual : requestLeft = requestRight := by
                apply Fin.ext
                omega
              cases requestsEqual
              have tailsEqual := inductionHypothesis
                (generation + requestLeft.val + 1) (List.cons.inj outputsAndTails).2
              cases tailsEqual
              rfl

noncomputable def semanticChecker : Checker Unit Bool Nat := by
  intro machine candidate
  classical
  exact decide (Valid machine candidate)

theorem semanticCheckerSound : CheckerSound semanticChecker := by
  intro machine candidate accepted
  classical
  change decide (Valid machine candidate) = true at accepted
  exact of_decide_eq_true accepted

def numberedMachine (generation : Nat) : Machine Unit Bool Nat where
  State := Unit
  step := fun _ _ _ => ((), generation)
  rel := fun _ _ => True

theorem numberedMachineSafe (generation : Nat) : Safe (numberedMachine generation) := by
  intro left right input secretLeft secretRight related
  exact ⟨rfl, trivial⟩

def numberedUpdate (generation increment : Nat) : Candidate (numberedMachine generation) where
  next := numberedMachine (generation + increment + 1)
  migrate := fun _ => ()

theorem numberedUpdateValid (generation increment : Nat) :
    Valid (numberedMachine generation) (numberedUpdate generation increment) := by
  constructor
  · exact numberedMachineSafe (generation + increment + 1)
  · intro left right related
    trivial

theorem numberedUpdateAccepted (generation increment : Nat) :
    semanticChecker (numberedMachine generation)
      (numberedUpdate generation increment) = true := by
  classical
  change decide (Valid (numberedMachine generation)
    (numberedUpdate generation increment)) = true
  exact decide_eq_true (numberedUpdateValid generation increment)

def strictChecker : Checker Unit Bool Nat := fun _ _ => false

theorem strictCheckerSound : CheckerSound strictChecker := by
  intro machine candidate accepted
  cases accepted

noncomputable def numberedSystem (generation : Nat) : Public Unit Bool Nat :=
  ⟨numberedMachine generation, numberedMachineSafe generation,
    semanticChecker, semanticCheckerSound⟩

theorem numberedUpdateIsAccepted (generation increment : Nat) :
    (numberedSystem generation).checker (numberedSystem generation).machine
      (numberedUpdate generation increment) = true :=
  numberedUpdateAccepted generation increment

theorem numberedTurnAccepted (generation increment : Nat)
    (trace : List (Event Nat)) (secret : Bool) :
    oneTurn ⟨numberedSystem generation, (), trace⟩
      (.update (numberedUpdate generation increment) semanticChecker
        semanticCheckerSound) secret =
      ⟨numberedSystem (generation + increment + 1), (), trace ++ [.accepted]⟩ := by
  have accepted := numberedUpdateIsAccepted generation increment
  simp only [oneTurn]
  rw [dite_eq_left accepted]
  rfl

theorem numberedTurnAcceptedWith (generation increment : Nat)
    (trace : List (Event Nat)) (secret : Bool)
    (replacement : Checker Unit Bool Nat) (proof : CheckerSound replacement) :
    oneTurn ⟨numberedSystem generation, (), trace⟩
      (.update (numberedUpdate generation increment) replacement proof) secret =
      ⟨⟨numberedMachine (generation + increment + 1),
          numberedMachineSafe (generation + increment + 1), replacement, proof⟩,
        (), trace ++ [.accepted]⟩ := by
  have accepted := numberedUpdateIsAccepted generation increment
  simp only [oneTurn]
  rw [dite_eq_left accepted]
  rfl

noncomputable def strictReplacementRun (generation : Nat) : Execution Unit Bool Nat :=
  oneTurn (⟨numberedSystem generation, (), []⟩ : Execution Unit Bool Nat)
    (.update (numberedUpdate generation 0) strictChecker strictCheckerSound) false

theorem strict_replacement_really_installed (generation : Nat) :
    (strictReplacementRun generation).trace = [.accepted] ∧
    (strictReplacementRun generation).system.checker
      (numberedMachine (generation + 1)) (numberedUpdate (generation + 1) 0) = false ∧
    semanticChecker (numberedMachine (generation + 1))
      (numberedUpdate (generation + 1) 0) = true := by
  have installed := numberedTurnAcceptedWith generation 0 [] false
    strictChecker strictCheckerSound
  refine ⟨?_, ?_, numberedUpdateAccepted (generation + 1) 0⟩
  · exact congrArg Execution.trace installed
  · exact congrArg (fun result : Execution Unit Bool Nat =>
      result.system.checker (numberedMachine (generation + 1))
        (numberedUpdate (generation + 1) 0)) installed

theorem numberedUpgradeObserve (generation increment : Nat)
    (trace : List (Event Nat)) (secret : Bool) :
    oneTurn
      (oneTurn ⟨numberedSystem generation, (), trace⟩
        (.update (numberedUpdate generation increment) semanticChecker
          semanticCheckerSound) secret)
      (.program ()) secret =
      ⟨numberedSystem (generation + increment + 1), (),
        trace ++ [.accepted, .output (generation + increment + 1)]⟩ := by
  have installed := congrArg
    (fun execution : Execution Unit Bool Nat => oneTurn execution (.program ()) secret)
    (numberedTurnAccepted generation increment trace secret)
  exact installed.trans (by
    simp [oneTurn, numberedSystem, numberedMachine, List.append_assoc])

theorem numberedUpgradeChanges (generation increment : Nat) :
    ((numberedMachine generation).step () () false).2 ≠
      (((numberedUpdate generation increment).next.step () () false)).2 := by
  change generation ≠ generation + increment + 1
  omega

noncomputable def realizeD2 (bits : Nat) :
    (turns generation : Nat) → List (Event Nat) →
      RequestTrace (2 ^ bits) turns → Execution Unit Bool Nat
  | 0, generation, seen, .nil => ⟨numberedSystem generation, (), seen⟩
  | turns + 1, generation, seen, .cons choice tail =>
      realizeD2 bits turns (generation + choice.val + 1)
        (seen ++ [.accepted, .output (generation + choice.val + 1)]) tail

theorem realizeD2_step (bits turns generation : Nat) (seen : List (Event Nat))
    (choice : Fin (2 ^ bits)) (tail : RequestTrace (2 ^ bits) turns) :
    realizeD2 bits (turns + 1) generation seen (.cons choice tail) =
      realizeD2 bits turns (generation + choice.val + 1)
        (oneTurn
          (oneTurn ⟨numberedSystem generation, (), seen⟩
            (.update (numberedUpdate generation choice.val) semanticChecker
              semanticCheckerSound) false)
          (.program ()) false).trace tail := by
  rw [numberedUpgradeObserve generation choice.val seen false]
  rfl

theorem realizeD2_trace (bits turns generation : Nat) (seen : List (Event Nat))
    (requests : RequestTrace (2 ^ bits) turns) :
    (realizeD2 bits turns generation seen requests).trace =
      seen ++ d2AcceptedTrace bits turns generation requests := by
  induction turns generalizing generation seen with
  | zero => cases requests; simp [realizeD2, d2AcceptedTrace]
  | succ remaining inductionHypothesis =>
      cases requests with
      | cons choice tail =>
          change (realizeD2 bits remaining (generation + choice.val + 1)
            (seen ++ [.accepted, .output (generation + choice.val + 1)]) tail).trace =
            seen ++ (.accepted :: .output (generation + choice.val + 1) ::
              d2AcceptedTrace bits remaining (generation + choice.val + 1) tail)
          have remainingTrace := inductionHypothesis (generation + choice.val + 1)
            (seen ++ [.accepted, .output (generation + choice.val + 1)]) tail
          exact remainingTrace.trans (by
            simp only [List.append_assoc, List.cons_append, List.nil_append])

theorem d2_actual_gate_bound_is_tight (bits turns : Nat) :
    Function.Injective (fun message : Fin (2 ^ (bits * turns)) =>
      (realizeD2 bits turns 0 [] (fullCapacityRequests bits turns message)).trace) := by
  intro left right sameTrace
  have sameSymbols :
      d2AcceptedTrace bits turns 0 (fullCapacityRequests bits turns left) =
        d2AcceptedTrace bits turns 0 (fullCapacityRequests bits turns right) := by
    simpa only [realizeD2_trace, List.nil_append] using sameTrace
  exact (d2_request_bound_is_tight bits turns)
    ((d2AcceptedTrace_injective bits turns 0) sameSymbols)

theorem d2_actual_gate_upper_bound (bits turns : Nat) {messages : Nat}
    (requests : Fin messages → RequestTrace (2 ^ bits) turns)
    (distinguishable : Function.Injective (fun secret =>
      (realizeD2 bits turns 0 [] (requests secret)).trace)) :
    messages ≤ 2 ^ (bits * turns) := by
  apply d2_request_upper_bound bits turns requests
  intro left right sameRequests
  exact distinguishable (congrArg (fun requestTrace =>
    (realizeD2 bits turns 0 [] requestTrace).trace) sameRequests)

def acceptedTrace : Nat → List (Event Nat)
  | 0 => []
  | turns + 1 => acceptedTrace turns ++ [.accepted]

theorem acceptedTrace_length (turns : Nat) : (acceptedTrace turns).length = turns := by
  induction turns with
  | zero => rfl
  | succ remaining inductionHypothesis => simp [acceptedTrace, inductionHypothesis]

theorem acceptedTrace_all_accepted (turns : Nat) :
    ∀ event ∈ acceptedTrace turns, event = (.accepted : Event Nat) := by
  induction turns with
  | zero => simp [acceptedTrace]
  | succ remaining inductionHypothesis =>
      intro event membership
      simp only [acceptedTrace, List.mem_append, List.mem_singleton] at membership
      rcases membership with earlier | latest
      · exact inductionHypothesis event earlier
      · exact latest

noncomputable def endlessExecution (turns : Nat) : Execution Unit Bool Nat :=
  ⟨numberedSystem turns, (), acceptedTrace turns⟩

theorem endlessExecution_step (turns : Nat) :
    oneTurn (endlessExecution turns)
      (.update (numberedUpdate turns 0) semanticChecker semanticCheckerSound) false =
      endlessExecution (turns + 1) := by
  simpa only [endlessExecution, acceptedTrace, Nat.add_zero] using
    numberedTurnAccepted turns 0 (acceptedTrace turns) false

theorem endlessExecution_n_accepted (turns : Nat) :
    (endlessExecution turns).trace.length = turns ∧
    ∀ event ∈ (endlessExecution turns).trace, event = .accepted := by
  exact ⟨acceptedTrace_length turns, acceptedTrace_all_accepted turns⟩

theorem endlessExecution_changes_behavior (turns : Nat) :
    (numberedMachine turns).step () () false ≠
      (numberedUpdate turns 0).next.step () () false := by
  simp [numberedMachine, numberedUpdate]

theorem two_distinct_accepted_updates (generation : Nat) :
    semanticChecker (numberedMachine generation) (numberedUpdate generation 0) = true ∧
    semanticChecker (numberedMachine generation) (numberedUpdate generation 1) = true ∧
    ((numberedUpdate generation 0).next.step () () false).2 ≠
      ((numberedUpdate generation 1).next.step () () false).2 := by
  refine ⟨numberedUpdateAccepted generation 0,
    numberedUpdateAccepted generation 1, ?_⟩
  simp [numberedUpdate, numberedMachine]

theorem update_choice_is_distinguishable (bits generation : Nat) :
    Function.Injective (fun choice : Fin (2 ^ bits) =>
      ((numberedUpdate generation choice.val).next.step () () false).2) := by
  intro first second sameOutput
  apply Fin.ext
  simp only [numberedUpdate, numberedMachine] at sameOutput
  omega

theorem update_choice_is_accepted (bits generation : Nat)
    (choice : Fin (2 ^ bits)) :
    semanticChecker (numberedMachine generation)
      (numberedUpdate generation choice.val) = true :=
  numberedUpdateAccepted generation choice.val

noncomputable def d2LeakRun : Bool → Execution Unit Bool Nat
  | false =>
      oneTurn
        (oneTurn (⟨numberedSystem 0, (), []⟩ : Execution Unit Bool Nat)
          (.update (numberedUpdate 0 0) semanticChecker semanticCheckerSound) false)
        (.program ()) false
  | true =>
      oneTurn
        (oneTurn (⟨numberedSystem 0, (), []⟩ : Execution Unit Bool Nat)
          (.update (numberedUpdate 0 1) semanticChecker semanticCheckerSound) true)
        (.program ()) true

theorem d2LeakRun_false : (d2LeakRun false).trace =
    [.accepted, .output 1] := by
  change (oneTurn
    (oneTurn (⟨numberedSystem 0, (), []⟩ : Execution Unit Bool Nat)
      (.update (numberedUpdate 0 0) semanticChecker semanticCheckerSound) false)
    (.program ()) false).trace = [.accepted, .output 1]
  have nextTrace := congrArg
    (fun execution : Execution Unit Bool Nat => (oneTurn execution (.program ()) false).trace)
    (numberedTurnAccepted 0 0 [] false)
  exact nextTrace.trans (by rfl)

theorem d2LeakRun_true : (d2LeakRun true).trace =
    [.accepted, .output 2] := by
  change (oneTurn
    (oneTurn (⟨numberedSystem 0, (), []⟩ : Execution Unit Bool Nat)
      (.update (numberedUpdate 0 1) semanticChecker semanticCheckerSound) true)
    (.program ()) true).trace = [.accepted, .output 2]
  have nextTrace := congrArg
    (fun execution : Execution Unit Bool Nat => (oneTurn execution (.program ()) true).trace)
    (numberedTurnAccepted 0 1 [] true)
  exact nextTrace.trans (by rfl)

theorem d2_zero_leak_fails_with_two_accepted_updates :
    (d2LeakRun false).trace ≠ (d2LeakRun true).trace := by
  rw [d2LeakRun_false, d2LeakRun_true]
  simp

end YanSonuclar

#print axioms YanSonuclar.d1_checker_replacement_safe
#print axioms YanSonuclar.semantic_transition_iff_certificate
#print axioms YanSonuclar.valid_updates_compose
#print axioms YanSonuclar.semantic_updates_compose
#print axioms YanSonuclar.semantic_safety_does_not_require_chosen_relation
#print axioms YanSonuclar.one_step_agreement_is_not_transition_safety
#print axioms YanSonuclar.trustAll_not_sound
#print axioms YanSonuclar.d2_request_upper_bound
#print axioms YanSonuclar.d2_request_bound_is_tight
#print axioms YanSonuclar.d2_actual_gate_bound_is_tight
#print axioms YanSonuclar.d2_actual_gate_upper_bound
#print axioms YanSonuclar.d2_zero_leak_fails_with_two_accepted_updates
#print axioms YanSonuclar.strict_replacement_really_installed
#print axioms YanSonuclar.endlessExecution_step
#print axioms YanSonuclar.endlessExecution_n_accepted
#print axioms YanSonuclar.endlessExecution_changes_behavior
