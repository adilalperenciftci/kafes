import Cekirdek.GenelSinir

universe u v w z m

namespace Kafes.Iliskisel

structure PairMonitor (Public : Type v) (Output : Type z) (Memory : Type m) where
  allowed : Memory → Public → (Bool × Output) → (Bool × Output) → Prop
  advance : Memory → Public → (Bool × Output) → (Bool × Output) → Memory

structure PairEvent (Public : Type v) (Output : Type z) where
  input : Public
  left : Bool × Output
  right : Bool × Output

inductive GoodTrace {Public : Type v} {Output : Type z} {Memory : Type m}
    (monitor : PairMonitor Public Output Memory) :
    Memory → List (PairEvent Public Output) → Prop
  | nil (memory : Memory) : GoodTrace monitor memory []
  | cons (memory : Memory) (input : Public) (left right : Bool × Output)
      (rest : List (PairEvent Public Output)) :
      monitor.allowed memory input left right →
      GoodTrace monitor (monitor.advance memory input left right) rest →
      GoodTrace monitor memory (⟨input, left, right⟩ :: rest)

variable {State : Type u} {Public : Type v} {Secret : Type w}
  {Output : Type z} {Memory : Type m}

def visibleEvent (rule : GenelSinir.Rule State Public Secret Output)
    (proposal : Proposal State Public Secret Output) (input : Public)
    (hidden : Secret) (execution : GenelSinir.Execution State Public Secret Output) :
    Bool × Output :=
  let accepted := rule execution.history proposal
  let program := if accepted then proposal.payload.target.program else execution.program
  let state := if accepted then proposal.payload.migrate execution.state else execution.state
  (accepted, (program.step state input hidden).2)

structure D1Certificate (monitor : PairMonitor Public Output Memory)
    (rule : GenelSinir.Rule State Public Secret Output) where
  relation : Memory →
    GenelSinir.Execution State Public Secret Output →
    GenelSinir.Execution State Public Secret Output → Prop
  closed : ∀ memory left right, relation memory left right →
    ∀ leftProposal rightProposal,
      (GenelSinir.publicTrace left = GenelSinir.publicTrace right →
        leftProposal = rightProposal) →
      ∀ input leftSecret rightSecret,
        let leftEvent := visibleEvent rule leftProposal input leftSecret left
        let rightEvent := visibleEvent rule rightProposal input rightSecret right
        monitor.allowed memory input leftEvent rightEvent ∧
          relation (monitor.advance memory input leftEvent rightEvent)
            (GenelSinir.advance rule leftProposal input leftSecret left)
            (GenelSinir.advance rule rightProposal input rightSecret right)

def pairTrace (rule : GenelSinir.Rule State Public Secret Output)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (leftSecret rightSecret : Nat → Secret) :
    (steps : Nat) →
    GenelSinir.Execution State Public Secret Output →
    GenelSinir.Execution State Public Secret Output →
    Nat → List (PairEvent Public Output)
  | 0, _, _, _ => []
  | steps + 1, left, right, offset =>
    let input := publicInput offset
    let leftProposal := attacker (GenelSinir.publicTrace left)
    let rightProposal := attacker (GenelSinir.publicTrace right)
    let leftEvent := visibleEvent rule leftProposal input (leftSecret offset) left
    let rightEvent := visibleEvent rule rightProposal input (rightSecret offset) right
    ⟨input, leftEvent, rightEvent⟩ ::
      pairTrace rule attacker publicInput leftSecret rightSecret steps
        (GenelSinir.advance rule leftProposal input (leftSecret offset) left)
        (GenelSinir.advance rule rightProposal input (rightSecret offset) right)
        (offset + 1)

theorem public_trace_advance (rule : GenelSinir.Rule State Public Secret Output)
    (proposal : Proposal State Public Secret Output) (input : Public)
    (hidden : Secret) (execution : GenelSinir.Execution State Public Secret Output) :
    GenelSinir.publicTrace (GenelSinir.advance rule proposal input hidden execution) =
      GenelSinir.publicTrace execution ++
        [visibleEvent rule proposal input hidden execution] := by
  simp [GenelSinir.publicTrace, GenelSinir.traceHistory, GenelSinir.advance,
    visibleEvent, List.reverse_cons]

theorem pair_trace_left (rule : GenelSinir.Rule State Public Secret Output)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (leftSecret rightSecret : Nat → Secret)
    (steps : Nat) (left right : GenelSinir.Execution State Public Secret Output)
    (offset : Nat) :
    GenelSinir.publicTrace (GenelSinir.forwardRun steps rule
      (GenelSinir.certifiedAttacker attacker) publicInput leftSecret left offset) =
      GenelSinir.publicTrace left ++
        (pairTrace rule attacker publicInput leftSecret rightSecret
          steps left right offset).map PairEvent.left := by
  induction steps generalizing left right offset with
  | zero => simp [GenelSinir.forwardRun, pairTrace]
  | succ steps inductionHypothesis =>
    let input := publicInput offset
    let leftProposal := attacker (GenelSinir.publicTrace left)
    let rightProposal := attacker (GenelSinir.publicTrace right)
    let nextLeft := GenelSinir.advance rule leftProposal input (leftSecret offset) left
    let nextRight := GenelSinir.advance rule rightProposal input (rightSecret offset) right
    have later := inductionHypothesis nextLeft nextRight (offset + 1)
    change GenelSinir.publicTrace (GenelSinir.forwardRun steps rule
        (GenelSinir.certifiedAttacker attacker) publicInput leftSecret nextLeft
        (offset + 1)) =
      GenelSinir.publicTrace left ++
        (⟨input, visibleEvent rule leftProposal input (leftSecret offset) left,
            visibleEvent rule rightProposal input (rightSecret offset) right⟩ ::
          pairTrace rule attacker publicInput leftSecret rightSecret
            steps nextLeft nextRight (offset + 1)).map PairEvent.left
    calc
      _ = GenelSinir.publicTrace nextLeft ++
            (pairTrace rule attacker publicInput leftSecret rightSecret
              steps nextLeft nextRight (offset + 1)).map PairEvent.left := later
      _ = GenelSinir.publicTrace left ++
            (⟨input, visibleEvent rule leftProposal input (leftSecret offset) left,
                visibleEvent rule rightProposal input (rightSecret offset) right⟩ ::
              pairTrace rule attacker publicInput leftSecret rightSecret
                steps nextLeft nextRight (offset + 1)).map PairEvent.left := by
                rw [public_trace_advance rule leftProposal input
                  (leftSecret offset) left]
                simp [List.append_assoc]

theorem pair_trace_right (rule : GenelSinir.Rule State Public Secret Output)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (leftSecret rightSecret : Nat → Secret)
    (steps : Nat) (left right : GenelSinir.Execution State Public Secret Output)
    (offset : Nat) :
    GenelSinir.publicTrace (GenelSinir.forwardRun steps rule
      (GenelSinir.certifiedAttacker attacker) publicInput rightSecret right offset) =
      GenelSinir.publicTrace right ++
        (pairTrace rule attacker publicInput leftSecret rightSecret
          steps left right offset).map PairEvent.right := by
  induction steps generalizing left right offset with
  | zero => simp [GenelSinir.forwardRun, pairTrace]
  | succ steps inductionHypothesis =>
    let input := publicInput offset
    let leftProposal := attacker (GenelSinir.publicTrace left)
    let rightProposal := attacker (GenelSinir.publicTrace right)
    let nextLeft := GenelSinir.advance rule leftProposal input (leftSecret offset) left
    let nextRight := GenelSinir.advance rule rightProposal input (rightSecret offset) right
    have later := inductionHypothesis nextLeft nextRight (offset + 1)
    change GenelSinir.publicTrace (GenelSinir.forwardRun steps rule
        (GenelSinir.certifiedAttacker attacker) publicInput rightSecret nextRight
        (offset + 1)) =
      GenelSinir.publicTrace right ++
        (⟨input, visibleEvent rule leftProposal input (leftSecret offset) left,
            visibleEvent rule rightProposal input (rightSecret offset) right⟩ ::
          pairTrace rule attacker publicInput leftSecret rightSecret
            steps nextLeft nextRight (offset + 1)).map PairEvent.right
    calc
      _ = GenelSinir.publicTrace nextRight ++
            (pairTrace rule attacker publicInput leftSecret rightSecret
              steps nextLeft nextRight (offset + 1)).map PairEvent.right := later
      _ = GenelSinir.publicTrace right ++
            (⟨input, visibleEvent rule leftProposal input (leftSecret offset) left,
                visibleEvent rule rightProposal input (rightSecret offset) right⟩ ::
              pairTrace rule attacker publicInput leftSecret rightSecret
                steps nextLeft nextRight (offset + 1)).map PairEvent.right := by
                rw [public_trace_advance rule rightProposal input
                  (rightSecret offset) right]
                simp [List.append_assoc]

theorem certified_pair_trace_projections
    (initial : Version State Public Secret Output) (start : State)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (leftSecret rightSecret : Nat → Secret)
    (steps : Nat) :
    let trace := pairTrace (GenelSinir.certifiedRule initial) attacker
      publicInput leftSecret rightSecret steps
      ⟨initial.description.program, start, []⟩
      ⟨initial.description.program, start, []⟩ 0
    trace.map PairEvent.left =
        Kafes.run steps attacker publicInput leftSecret initial start [] 0 ∧
      trace.map PairEvent.right =
        Kafes.run steps attacker publicInput rightSecret initial start [] 0 := by
  let initialExecution : GenelSinir.Execution State Public Secret Output :=
    ⟨initial.description.program, start, []⟩
  constructor
  · have marginal := pair_trace_left (GenelSinir.certifiedRule initial)
      attacker publicInput leftSecret rightSecret steps
      initialExecution initialExecution 0
    have bridge := GenelSinir.certified_forward_bridge initial attacker
      publicInput leftSecret steps initialExecution 0 rfl
    calc
      _ = GenelSinir.publicTrace (GenelSinir.forwardRun steps
          (GenelSinir.certifiedRule initial)
          (GenelSinir.certifiedAttacker attacker) publicInput leftSecret
          initialExecution 0) := by
            simpa [initialExecution, GenelSinir.publicTrace,
              GenelSinir.traceHistory] using marginal.symm
      _ = Kafes.run steps attacker publicInput leftSecret
          initial start [] 0 := by
            simpa [initialExecution, GenelSinir.publicTrace,
              GenelSinir.traceHistory, GenelSinir.certificateAt] using bridge.symm
  · have marginal := pair_trace_right (GenelSinir.certifiedRule initial)
      attacker publicInput leftSecret rightSecret steps
      initialExecution initialExecution 0
    have bridge := GenelSinir.certified_forward_bridge initial attacker
      publicInput rightSecret steps initialExecution 0 rfl
    calc
      _ = GenelSinir.publicTrace (GenelSinir.forwardRun steps
          (GenelSinir.certifiedRule initial)
          (GenelSinir.certifiedAttacker attacker) publicInput rightSecret
          initialExecution 0) := by
            simpa [initialExecution, GenelSinir.publicTrace,
              GenelSinir.traceHistory] using marginal.symm
      _ = Kafes.run steps attacker publicInput rightSecret
          initial start [] 0 := by
            simpa [initialExecution, GenelSinir.publicTrace,
              GenelSinir.traceHistory, GenelSinir.certificateAt] using bridge.symm

theorem adaptive_safe (monitor : PairMonitor Public Output Memory)
    (rule : GenelSinir.Rule State Public Secret Output)
    (certificate : D1Certificate monitor rule)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (leftSecret rightSecret : Nat → Secret)
    (steps : Nat) (memory : Memory)
    (left right : GenelSinir.Execution State Public Secret Output)
    (offset : Nat) (related : certificate.relation memory left right) :
    GoodTrace monitor memory
      (pairTrace rule attacker publicInput leftSecret rightSecret
        steps left right offset) := by
  induction steps generalizing memory left right offset with
  | zero => exact GoodTrace.nil memory
  | succ steps inductionHypothesis =>
    let input := publicInput offset
    let leftProposal := attacker (GenelSinir.publicTrace left)
    let rightProposal := attacker (GenelSinir.publicTrace right)
    have compatible :
        GenelSinir.publicTrace left = GenelSinir.publicTrace right →
          leftProposal = rightProposal := by
      intro same
      exact congrArg attacker same
    have oneStep := certificate.closed memory left right related
      leftProposal rightProposal compatible input
      (leftSecret offset) (rightSecret offset)
    change GoodTrace monitor memory
      (⟨input,
          visibleEvent rule leftProposal input (leftSecret offset) left,
          visibleEvent rule rightProposal input (rightSecret offset) right⟩ ::
        pairTrace rule attacker publicInput leftSecret rightSecret steps
          (GenelSinir.advance rule leftProposal input (leftSecret offset) left)
          (GenelSinir.advance rule rightProposal input (rightSecret offset) right)
          (offset + 1))
    exact GoodTrace.cons _ _ _ _ _ oneStep.1
      (inductionHypothesis _ _ _ _ oneStep.2)

theorem infinite_adaptive_safe (monitor : PairMonitor Public Output Memory)
    (rule : GenelSinir.Rule State Public Secret Output)
    (certificate : D1Certificate monitor rule) (initial : Program State Public Secret Output)
    (start : State) (memory : Memory)
    (initialRelated : certificate.relation memory
      ⟨initial, start, []⟩ ⟨initial, start, []⟩)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (leftSecret rightSecret : Nat → Secret)
    (steps : Nat) :
    GoodTrace monitor memory
      (pairTrace rule attacker publicInput leftSecret rightSecret steps
        ⟨initial, start, []⟩ ⟨initial, start, []⟩ 0) :=
  adaptive_safe monitor rule certificate attacker publicInput leftSecret rightSecret
    steps memory _ _ 0 initialRelated

def GoodSuffix (monitor : PairMonitor Public Output Memory)
    (program : Program State Public Secret Output) :
    Memory → State → State → List (Public × Secret × Secret) → Prop
  | _, _, _, [] => True
  | memory, left, right, (input, leftSecret, rightSecret) :: rest =>
    let leftResult := program.step left input leftSecret
    let rightResult := program.step right input rightSecret
    let leftEvent := (false, leftResult.2)
    let rightEvent := (false, rightResult.2)
    monitor.allowed memory input leftEvent rightEvent ∧
      GoodSuffix monitor program
        (monitor.advance memory input leftEvent rightEvent)
        leftResult.1 rightResult.1 rest

def FutureSafe (monitor : PairMonitor Public Output Memory)
    (program : Program State Public Secret Output) (memory : Memory)
    (left right : State) : Prop :=
  ∀ choices : List (Public × Secret × Secret),
    GoodSuffix monitor program memory left right choices

def ValidSuffix (monitor : PairMonitor Public Output Memory)
    (program : Program State Public Secret Output)
    (relation : Memory → State → State → Prop) : Prop :=
  ∀ memory left right, relation memory left right →
    ∀ input leftSecret rightSecret,
      let leftResult := program.step left input leftSecret
      let rightResult := program.step right input rightSecret
      let leftEvent := (false, leftResult.2)
      let rightEvent := (false, rightResult.2)
      monitor.allowed memory input leftEvent rightEvent ∧
        relation (monitor.advance memory input leftEvent rightEvent)
          leftResult.1 rightResult.1

theorem valid_future_safe (monitor : PairMonitor Public Output Memory)
    (program : Program State Public Secret Output)
    (relation : Memory → State → State → Prop)
    (valid : ValidSuffix monitor program relation)
    (memory : Memory) (left right : State) (related : relation memory left right) :
    FutureSafe monitor program memory left right := by
  intro choices
  induction choices generalizing memory left right with
  | nil => trivial
  | cons head rest inductionHypothesis =>
    rcases head with ⟨input, leftSecret, rightSecret⟩
    have oneStep := valid memory left right related input leftSecret rightSecret
    exact ⟨oneStep.1, inductionHypothesis _ _ _ oneStep.2⟩

theorem future_safe_valid (monitor : PairMonitor Public Output Memory)
    (program : Program State Public Secret Output) :
    ValidSuffix monitor program (FutureSafe monitor program) := by
  intro memory left right related input leftSecret rightSecret
  constructor
  · exact (related [(input, leftSecret, rightSecret)]).1
  · intro choices
    exact (related ((input, leftSecret, rightSecret) :: choices)).2

def TransitionSafe (monitor : PairMonitor Public Output Memory)
    (old : Memory → State → State → Prop)
    (program : Program State Public Secret Output)
    (migration : State → State) : Prop :=
  ∀ memory left right, old memory left right →
    FutureSafe monitor program memory (migration left) (migration right)

theorem transition_safe_iff_certificate
    (monitor : PairMonitor Public Output Memory)
    (old : Memory → State → State → Prop)
    (program : Program State Public Secret Output)
    (migration : State → State) :
    TransitionSafe monitor old program migration ↔
      ∃ relation : Memory → State → State → Prop,
        ValidSuffix monitor program relation ∧
          ∀ memory left right, old memory left right →
            relation memory (migration left) (migration right) := by
  constructor
  · intro safe
    exact ⟨FutureSafe monitor program, future_safe_valid monitor program, safe⟩
  · rintro ⟨relation, valid, bridge⟩ memory left right related
    exact valid_future_safe monitor program relation valid
      memory _ _ (bridge memory left right related)

theorem bridge_composition (first second third : Memory → State → State → Prop)
    (firstMigration secondMigration : State → State)
    (firstBridge : ∀ memory left right, first memory left right →
      second memory (firstMigration left) (firstMigration right))
    (secondBridge : ∀ memory left right, second memory left right →
      third memory (secondMigration left) (secondMigration right)) :
    ∀ memory left right, first memory left right →
      third memory (secondMigration (firstMigration left))
        (secondMigration (firstMigration right)) := by
  intro memory left right related
  exact secondBridge memory _ _ (firstBridge memory left right related)

theorem composed_transition_safe
    (monitor : PairMonitor Public Output Memory)
    (first second third : Memory → State → State → Prop)
    (program : Program State Public Secret Output)
    (finalValid : ValidSuffix monitor program third)
    (firstMigration secondMigration : State → State)
    (firstBridge : ∀ memory left right, first memory left right →
      second memory (firstMigration left) (firstMigration right))
    (secondBridge : ∀ memory left right, second memory left right →
      third memory (secondMigration left) (secondMigration right)) :
    TransitionSafe monitor first program (secondMigration ∘ firstMigration) := by
  intro memory left right related
  exact valid_future_safe monitor program third finalValid memory _ _
    (bridge_composition first second third firstMigration secondMigration
      firstBridge secondBridge memory left right related)

def mismatchBudget : PairMonitor Unit Bool Nat :=
  { allowed := fun remaining _ left right =>
      left.1 = right.1 ∧ (left.2 ≠ right.2 → 0 < remaining)
    advance := fun remaining _ left right =>
      if left.2 = right.2 then remaining else remaining - 1 }

theorem zero_budget_allowed_iff (input : Unit) (left right : Bool × Bool) :
    mismatchBudget.allowed 0 input left right ↔ left = right := by
  constructor
  · intro allowed
    have sameDecision : left.1 = right.1 := allowed.1
    have sameOutput : left.2 = right.2 := by
      by_cases same : left.2 = right.2
      · exact same
      · have impossible : 0 < (0 : Nat) := allowed.2 same
        simp at impossible
    exact Prod.ext sameDecision sameOutput
  · intro same
    subst right
    exact ⟨rfl, by intro different; exact False.elim (different rfl)⟩

theorem zero_good_trace_iff (trace : List (PairEvent Unit Bool)) :
    GoodTrace mismatchBudget 0 trace ↔
      trace.map PairEvent.left = trace.map PairEvent.right := by
  constructor
  · intro safe
    induction trace with
    | nil => rfl
    | cons head rest inductionHypothesis =>
      cases head with
      | mk input left right =>
        cases safe with
        | cons _ _ _ _ _ allowed tail =>
          have same := (zero_budget_allowed_iff input left right).mp allowed
          have nextZero : mismatchBudget.advance 0 input left right = 0 := by
            rw [same]
            simp [mismatchBudget]
          have restSafe : GoodTrace mismatchBudget 0 rest := by
            simpa [nextZero] using tail
          simpa [same] using inductionHypothesis restSafe
  · intro same
    induction trace with
    | nil => exact GoodTrace.nil 0
    | cons head rest inductionHypothesis =>
      cases head with
      | mk input left right =>
        have heads := (List.cons.inj same).1
        have tails := (List.cons.inj same).2
        change left = right at heads
        have nextZero : mismatchBudget.advance 0 input left right = 0 := by
          rw [heads]
          simp [mismatchBudget]
        exact GoodTrace.cons 0 input left right rest
          ((zero_budget_allowed_iff input left right).2 heads)
          (by simpa [nextZero] using inductionHypothesis tails)

theorem certified_core_has_zero_budget
    (initial : Version State Unit Secret Bool) (start : State)
    (initialRelated : initial.description.relation start start)
    (attacker : List (Bool × Bool) → Proposal State Unit Secret Bool)
    (publicInput : Nat → Unit) (leftSecret rightSecret : Nat → Secret)
    (steps : Nat) :
    GoodTrace mismatchBudget 0
      (pairTrace (GenelSinir.certifiedRule initial) attacker
        publicInput leftSecret rightSecret steps
        ⟨initial.description.program, start, []⟩
        ⟨initial.description.program, start, []⟩ 0) := by
  apply (zero_good_trace_iff _).2
  have projections := certified_pair_trace_projections initial start
    attacker publicInput leftSecret rightSecret steps
  calc
    _ = Kafes.run steps attacker publicInput leftSecret initial start [] 0 := projections.1
    _ = Kafes.run steps attacker publicInput rightSecret initial start [] 0 :=
      infinite_updates_safe initial start initialRelated attacker
        publicInput leftSecret rightSecret steps
    _ = _ := projections.2.symm

theorem zero_future_iff_noninterference
    (program : Program State Unit Secret Bool) (left right : State) :
    FutureSafe mismatchBudget program 0 left right ↔
      ObservationallyEqual program left right := by
  constructor
  · intro future
    have valid : Valid program
        (fun first second => FutureSafe mismatchBudget program 0 first second) := by
      intro first second related input leftSecret rightSecret
      have oneStep := future_safe_valid mismatchBudget program
        0 first second related input leftSecret rightSecret
      have sameEvent := (zero_budget_allowed_iff input
        (false, (program.step first input leftSecret).2)
        (false, (program.step second input rightSecret).2)).mp oneStep.1
      have sameOutput := congrArg Prod.snd sameEvent
      exact ⟨sameOutput, by simpa [mismatchBudget, sameOutput] using oneStep.2⟩
    exact valid_observationally_equal program _ valid left right future
  · intro observational
    have valid : ValidSuffix mismatchBudget program
        (fun _ first second => ObservationallyEqual program first second) := by
      intro memory first second related input leftSecret rightSecret
      have oneStep := observationally_equal_valid program
        first second related input leftSecret rightSecret
      constructor
      · simp [mismatchBudget, oneStep.1]
      · simpa [mismatchBudget, oneStep.1] using oneStep.2
    exact valid_future_safe mismatchBudget program _ valid
      0 left right observational

theorem zero_transition_iff_original
    (old : State → State → Prop)
    (program : Program State Unit Secret Bool) (migration : State → State) :
    TransitionSafe mismatchBudget
        (fun memory left right => memory = 0 ∧ old left right) program migration ↔
      Kafes.TransitionSafe old program migration := by
  constructor
  · intro safe left right related
    exact (zero_future_iff_noninterference program _ _).mp
      (safe 0 left right ⟨rfl, related⟩)
  · intro safe memory left right related
    rcases related with ⟨rfl, oldRelated⟩
    exact (zero_future_iff_noninterference program _ _).mpr
      (safe left right oldRelated)

namespace BudgetExample

def oldProgram : Program Bool Unit Bool Bool :=
  { step := fun state _ hidden => (true, if state then false else hidden) }

def newProgram : Program Bool Unit Bool Bool :=
  { step := fun state _ hidden => (false, if state then hidden else false) }

def oldRelation (remaining : Nat) (left right : Bool) : Prop :=
  (remaining = 1 ∧ left = false ∧ right = false) ∨
    (left = true ∧ right = true)

theorem old_valid : ValidSuffix mismatchBudget oldProgram oldRelation := by
  intro remaining left right related input leftSecret rightSecret
  rcases related with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [oldProgram, mismatchBudget, oldRelation]
  · simp [oldProgram, mismatchBudget, oldRelation]

theorem old_fresh_safe : FutureSafe mismatchBudget oldProgram 1 false false :=
  valid_future_safe mismatchBudget oldProgram oldRelation old_valid
    1 false false (Or.inl ⟨rfl, rfl, rfl⟩)

theorem old_not_noninterfering : ¬ ObservationallyEqual oldProgram false false := by
  intro safe
  have mismatch := safe [((), false, true)]
  simp [oldProgram, outputs, leftInputs, rightInputs] at mismatch

def newFreshRelation (_ : Nat) (left right : Bool) : Prop :=
  left = false ∧ right = false

theorem new_valid : ValidSuffix mismatchBudget newProgram newFreshRelation := by
  intro remaining left right related input leftSecret rightSecret
  rcases related with ⟨rfl, rfl⟩
  simp [newProgram, mismatchBudget, newFreshRelation]

theorem new_fresh_safe : FutureSafe mismatchBudget newProgram 1 false false :=
  valid_future_safe mismatchBudget newProgram newFreshRelation new_valid
    1 false false ⟨rfl, rfl⟩

theorem new_fresh_noninterfering :
    ObservationallyEqual newProgram false false := by
  apply valid_observationally_equal newProgram
    (fun left right => left = false ∧ right = false)
  · intro left right related input leftSecret rightSecret
    rcases related with ⟨rfl, rfl⟩
    simp [newProgram]
  · exact ⟨rfl, rfl⟩

theorem first_step_spends_budget :
    oldProgram.step false () false = (true, false) ∧
      oldProgram.step false () true = (true, true) ∧
      mismatchBudget.advance 1 () (false, false) (false, true) = 0 := by
  decide +kernel

theorem depleted_pair_reachable :
    oldRelation
      (mismatchBudget.advance 1 ()
        (false, (oldProgram.step false () false).2)
        (false, (oldProgram.step false () true).2))
      (oldProgram.step false () false).1
      (oldProgram.step false () true).1 := by
  simp [oldRelation, mismatchBudget, oldProgram]

theorem reachable_migration_unsafe :
    ¬ FutureSafe mismatchBudget newProgram
      (mismatchBudget.advance 1 ()
        (false, (oldProgram.step false () false).2)
        (false, (oldProgram.step false () true).2))
      (oldProgram.step false () false).1
      (oldProgram.step false () true).1 := by
  intro safe
  have contradiction := safe [((), false, true)]
  simp [GoodSuffix, mismatchBudget, newProgram, oldProgram] at contradiction

theorem live_transition_fails :
    ¬ TransitionSafe mismatchBudget oldRelation newProgram id := by
  intro safe
  have contradiction := safe 0 true true (Or.inr ⟨rfl, rfl⟩)
    [((), false, true)]
  simp [GoodSuffix, mismatchBudget, newProgram] at contradiction

def harmlessProgram : Program Bool Unit Bool Bool :=
  { step := fun state _ _ => (state, false) }

theorem harmless_valid : ValidSuffix mismatchBudget harmlessProgram oldRelation := by
  intro remaining left right related input leftSecret rightSecret
  rcases related with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [harmlessProgram, mismatchBudget, oldRelation]
  · simp [harmlessProgram, mismatchBudget, oldRelation]

theorem harmless_live_safe :
    TransitionSafe mismatchBudget oldRelation harmlessProgram id := by
  apply (transition_safe_iff_certificate mismatchBudget oldRelation
    harmlessProgram id).2
  exact ⟨oldRelation, harmless_valid, by intro memory left right related; exact related⟩

theorem harmless_changes_behavior :
    (oldProgram.step false () true).2 ≠
      (harmlessProgram.step false () true).2 := by decide +kernel

def rejectingRule : GenelSinir.Rule Bool Unit Bool Bool := fun _ _ => false

def oldExecutionRelation (remaining : Nat)
    (left right : GenelSinir.Execution Bool Unit Bool Bool) : Prop :=
  oldRelation remaining left.state right.state ∧
    left.program = oldProgram ∧ right.program = oldProgram

def rejectingCertificate : D1Certificate mismatchBudget rejectingRule :=
  { relation := oldExecutionRelation
    closed := by
      intro remaining left right related leftProposal rightProposal
        compatible input leftSecret rightSecret
      rcases related with ⟨states, leftProgram, rightProgram⟩
      have oneStep := old_valid remaining left.state right.state states
        input leftSecret rightSecret
      constructor
      · simpa [visibleEvent, rejectingRule, leftProgram, rightProgram]
          using oneStep.1
      · constructor
        · simpa [visibleEvent, rejectingRule, oldExecutionRelation,
            GenelSinir.advance, leftProgram, rightProgram] using oneStep.2
        · constructor
          · simp [GenelSinir.advance, rejectingRule, leftProgram]
          · simp [GenelSinir.advance, rejectingRule, rightProgram] }

theorem arbitrary_d1_one_leak_safe
    (attacker : List (Bool × Bool) → Proposal Bool Unit Bool Bool)
    (publicInput : Nat → Unit) (leftSecret rightSecret : Nat → Bool)
    (steps : Nat) :
    GoodTrace mismatchBudget 1
      (pairTrace rejectingRule attacker publicInput leftSecret rightSecret
        steps ⟨oldProgram, false, []⟩ ⟨oldProgram, false, []⟩ 0) :=
  infinite_adaptive_safe mismatchBudget rejectingRule rejectingCertificate
    oldProgram false 1
    ⟨Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    attacker publicInput leftSecret rightSecret steps

def inertVerifier : Verifier Bool Unit Bool Bool :=
  { check := fun _ _ => false
    sound := by intro old payload accepted; cases accepted }

def branchProposal (flag : Bool) : Proposal Bool Unit Bool Bool :=
  { payload :=
      { target := { program := harmlessProgram, relation := fun _ _ => True }
        migrate := id }
    newVerifier := if flag then some inertVerifier else none }

def branchAttacker (history : List (Bool × Bool)) : Proposal Bool Unit Bool Bool :=
  branchProposal (history == [(false, true)])

def branchRule : GenelSinir.Rule Bool Unit Bool Bool :=
  fun history proposal =>
    if history.isEmpty then false else proposal.newVerifier.isSome

theorem branching_trace :
    pairTrace branchRule branchAttacker (fun _ => ()) (fun _ => false)
      (fun _ => true) 2 ⟨oldProgram, false, []⟩ ⟨oldProgram, false, []⟩ 0 =
    [⟨(), (false, false), (false, true)⟩,
     ⟨(), (false, false), (true, false)⟩] := by
  rfl

theorem branching_decision_breaks_budget :
    ¬ GoodTrace mismatchBudget 1
      (pairTrace branchRule branchAttacker (fun _ => ()) (fun _ => false)
        (fun _ => true) 2 ⟨oldProgram, false, []⟩
        ⟨oldProgram, false, []⟩ 0) := by
  rw [branching_trace]
  intro safe
  cases safe with
  | cons _ _ _ _ _ _ tail =>
    cases tail with
    | cons _ _ _ _ _ allowed _ =>
      have contradiction : (false : Bool) = true := allowed.1
      cases contradiction

theorem branching_has_no_initial_certificate
    (certificate : D1Certificate mismatchBudget branchRule) :
    ¬ certificate.relation 1
      ⟨oldProgram, false, []⟩ ⟨oldProgram, false, []⟩ := by
  intro related
  have safe := infinite_adaptive_safe mismatchBudget branchRule certificate
    oldProgram false 1 related branchAttacker (fun _ => ())
    (fun _ => false) (fun _ => true) 2
  exact branching_decision_breaks_budget safe

def constantTrue (program : Program Bool Unit Bool Bool) : Prop :=
  ∀ state hidden, program.step state () hidden = (state, true)

def constantTrueCheck (program : Program Bool Unit Bool Bool) : Bool :=
  decide (program.step false () false = (false, true) ∧
    program.step false () true = (false, true) ∧
    program.step true () false = (true, true) ∧
    program.step true () true = (true, true))

theorem constant_true_of_check (program : Program Bool Unit Bool Bool)
    (accepted : constantTrueCheck program = true) : constantTrue program := by
  have tests : program.step false () false = (false, true) ∧
      program.step false () true = (false, true) ∧
      program.step true () false = (true, true) ∧
      program.step true () true = (true, true) := by
    exact of_decide_eq_true accepted
  intro state hidden
  cases state <;> cases hidden <;> simp_all

def firstStepRule : GenelSinir.Rule Bool Unit Bool Bool :=
  fun history proposal =>
    if history.isEmpty then constantTrueCheck proposal.payload.target.program
    else false

def constantTrueProgram : Program Bool Unit Bool Bool :=
  { step := fun state _ _ => (state, true) }

def acceptedProposal : Proposal Bool Unit Bool Bool :=
  { payload :=
      { target := { program := constantTrueProgram, relation := fun _ _ => True }
        migrate := id }
    newVerifier := none }

theorem accepted_first_update :
    firstStepRule [] acceptedProposal = true := by decide +kernel

theorem accepted_update_changes_behavior :
    (oldProgram.step false () false).2 ≠
      (acceptedProposal.payload.target.program.step
        (acceptedProposal.payload.migrate false) () false).2 := by decide +kernel

def firstStepRelation (remaining : Nat)
    (left right : GenelSinir.Execution Bool Unit Bool Bool) : Prop :=
  (left.history = [] ∧ right.history = [] ∧ remaining = 1 ∧
    left.state = false ∧ right.state = false ∧
    left.program = oldProgram ∧ right.program = oldProgram) ∨
  (left.history ≠ [] ∧ right.history ≠ [] ∧
    ((oldRelation remaining left.state right.state ∧
        left.program = oldProgram ∧ right.program = oldProgram) ∨
      (constantTrue left.program ∧ constantTrue right.program)))

theorem first_step_rule_nonempty
    (history : GenelSinir.History Bool Unit Bool Bool) (nonempty : history ≠ [])
    (proposal : Proposal Bool Unit Bool Bool) :
    firstStepRule history proposal = false := by
  cases history with
  | nil => exact False.elim (nonempty rfl)
  | cons entry rest => rfl

def firstStepCertificate : D1Certificate mismatchBudget firstStepRule :=
  { relation := firstStepRelation
    closed := by
      intro remaining left right related leftProposal rightProposal
        compatible input leftSecret rightSecret
      rcases related with
        ⟨leftHistory, rightHistory, rfl, leftState, rightState,
          leftProgram, rightProgram⟩ |
        ⟨leftHistory, rightHistory, later⟩
      · have sameProposal : leftProposal = rightProposal :=
          compatible (by simp [GenelSinir.publicTrace, GenelSinir.traceHistory,
            leftHistory, rightHistory])
        subst rightProposal
        by_cases accepted : constantTrueCheck leftProposal.payload.target.program = true
        · have constant := constant_true_of_check _ accepted
          have firstDecision : firstStepRule left.history leftProposal = true := by
            simpa [firstStepRule, leftHistory] using accepted
          have secondDecision : firstStepRule right.history leftProposal = true := by
            simpa [firstStepRule, rightHistory] using accepted
          have firstEvent : visibleEvent firstStepRule leftProposal
              input leftSecret left = (true, true) := by
            simp [visibleEvent, firstDecision, leftState,
              constant (leftProposal.payload.migrate false) leftSecret]
          have secondEvent : visibleEvent firstStepRule leftProposal
              input rightSecret right = (true, true) := by
            simp [visibleEvent, secondDecision, rightState,
              constant (leftProposal.payload.migrate false) rightSecret]
          constructor
          · simp [firstEvent, secondEvent, mismatchBudget]
          · change firstStepRelation
              (mismatchBudget.advance 1 input
                (visibleEvent firstStepRule leftProposal input leftSecret left)
                (visibleEvent firstStepRule leftProposal input rightSecret right))
              (GenelSinir.advance firstStepRule leftProposal input leftSecret left)
              (GenelSinir.advance firstStepRule leftProposal input rightSecret right)
            rw [firstEvent, secondEvent]
            apply Or.inr
            refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
            · simp [GenelSinir.advance]
            · simp [GenelSinir.advance]
            · simpa [GenelSinir.advance, firstDecision] using constant
            · simpa [GenelSinir.advance, secondDecision] using constant
        · have firstDecision : firstStepRule left.history leftProposal = false := by
            simpa [firstStepRule, leftHistory] using accepted
          have secondDecision : firstStepRule right.history leftProposal = false := by
            simpa [firstStepRule, rightHistory] using accepted
          have firstEvent : visibleEvent firstStepRule leftProposal
              input leftSecret left = (false, leftSecret) := by
            simp [visibleEvent, firstDecision, leftProgram, leftState, oldProgram]
          have secondEvent : visibleEvent firstStepRule leftProposal
              input rightSecret right = (false, rightSecret) := by
            simp [visibleEvent, secondDecision, rightProgram, rightState, oldProgram]
          constructor
          · simp [firstEvent, secondEvent, mismatchBudget]
          · change firstStepRelation
              (mismatchBudget.advance 1 input
                (visibleEvent firstStepRule leftProposal input leftSecret left)
                (visibleEvent firstStepRule leftProposal input rightSecret right))
              (GenelSinir.advance firstStepRule leftProposal input leftSecret left)
              (GenelSinir.advance firstStepRule leftProposal input rightSecret right)
            rw [firstEvent, secondEvent]
            apply Or.inr
            refine ⟨?_, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
            · simp [GenelSinir.advance]
            · simp [GenelSinir.advance]
            · simp [oldRelation, GenelSinir.advance, firstDecision,
                secondDecision, leftProgram, rightProgram, leftState,
                rightState, oldProgram]
            · simp [GenelSinir.advance, firstDecision, leftProgram]
            · simp [GenelSinir.advance, secondDecision, rightProgram]
      · have firstDecision := first_step_rule_nonempty left.history
          leftHistory leftProposal
        have secondDecision := first_step_rule_nonempty right.history
          rightHistory rightProposal
        rcases later with ⟨states, leftProgram, rightProgram⟩ |
          ⟨firstConstant, secondConstant⟩
        · have previous := rejectingCertificate.closed remaining left right
            ⟨states, leftProgram, rightProgram⟩ leftProposal rightProposal
            compatible input leftSecret rightSecret
          have sameLeftEvent : visibleEvent firstStepRule leftProposal
              input leftSecret left =
              visibleEvent rejectingRule leftProposal input leftSecret left := by
            simp [visibleEvent, rejectingRule, firstDecision]
          have sameRightEvent : visibleEvent firstStepRule rightProposal
              input rightSecret right =
              visibleEvent rejectingRule rightProposal input rightSecret right := by
            simp [visibleEvent, rejectingRule, secondDecision]
          have sameLeftStep : GenelSinir.advance firstStepRule leftProposal
              input leftSecret left =
              GenelSinir.advance rejectingRule leftProposal input leftSecret left := by
            simp [GenelSinir.advance, rejectingRule, firstDecision]
          have sameRightStep : GenelSinir.advance firstStepRule rightProposal
              input rightSecret right =
              GenelSinir.advance rejectingRule rightProposal input rightSecret right := by
            simp [GenelSinir.advance, rejectingRule, secondDecision]
          constructor
          · simpa [sameLeftEvent, sameRightEvent] using previous.1
          · change firstStepRelation
              (mismatchBudget.advance remaining input
                (visibleEvent firstStepRule leftProposal input leftSecret left)
                (visibleEvent firstStepRule rightProposal input rightSecret right))
              (GenelSinir.advance firstStepRule leftProposal input leftSecret left)
              (GenelSinir.advance firstStepRule rightProposal input rightSecret right)
            rw [sameLeftEvent, sameRightEvent, sameLeftStep, sameRightStep]
            exact Or.inr ⟨by simp [GenelSinir.advance],
              by simp [GenelSinir.advance], Or.inl previous.2⟩
        · have firstEvent : visibleEvent firstStepRule leftProposal
              input leftSecret left = (false, true) := by
            simp [visibleEvent, firstDecision,
              firstConstant left.state leftSecret]
          have secondEvent : visibleEvent firstStepRule rightProposal
              input rightSecret right = (false, true) := by
            simp [visibleEvent, secondDecision,
              secondConstant right.state rightSecret]
          constructor
          · simp [firstEvent, secondEvent, mismatchBudget]
          · change firstStepRelation
              (mismatchBudget.advance remaining input
                (visibleEvent firstStepRule leftProposal input leftSecret left)
                (visibleEvent firstStepRule rightProposal input rightSecret right))
              (GenelSinir.advance firstStepRule leftProposal input leftSecret left)
              (GenelSinir.advance firstStepRule rightProposal input rightSecret right)
            rw [firstEvent, secondEvent]
            exact Or.inr ⟨by simp [GenelSinir.advance],
              by simp [GenelSinir.advance],
              Or.inr ⟨by simpa [GenelSinir.advance, firstDecision]
                using firstConstant,
                by simpa [GenelSinir.advance, secondDecision]
                  using secondConstant⟩⟩ }

theorem arbitrary_d1_with_acceptance_safe
    (attacker : List (Bool × Bool) → Proposal Bool Unit Bool Bool)
    (publicInput : Nat → Unit) (leftSecret rightSecret : Nat → Bool)
    (steps : Nat) :
    GoodTrace mismatchBudget 1
      (pairTrace firstStepRule attacker publicInput leftSecret rightSecret
        steps ⟨oldProgram, false, []⟩ ⟨oldProgram, false, []⟩ 0) :=
  infinite_adaptive_safe mismatchBudget firstStepRule firstStepCertificate
    oldProgram false 1
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    attacker publicInput leftSecret rightSecret steps

theorem accepted_update_trace :
    pairTrace firstStepRule (fun _ => acceptedProposal) (fun _ => ())
      (fun _ => false) (fun _ => true) 2
      ⟨oldProgram, false, []⟩ ⟨oldProgram, false, []⟩ 0 =
        [⟨(), (true, true), (true, true)⟩,
         ⟨(), (false, true), (false, true)⟩] := by
  rfl

end BudgetExample

namespace ZeroExample

def memoryProgram : Program Bool Unit Bool Bool :=
  { step := fun _ _ hidden => (hidden, false) }

def stateProgram : Program Bool Unit Bool Bool :=
  { step := fun state _ _ => (state, state) }

def oldRelation (memory : Nat) (_ _ : Bool) : Prop := memory = 0

theorem memory_valid : ValidSuffix mismatchBudget memoryProgram oldRelation := by
  intro memory left right related input leftSecret rightSecret
  subst memory
  simp [memoryProgram, mismatchBudget, oldRelation]

theorem memory_fresh_safe :
    FutureSafe mismatchBudget memoryProgram 0 false false :=
  valid_future_safe mismatchBudget memoryProgram oldRelation memory_valid
    0 false false rfl

theorem memory_fresh_noninterfering :
    ObservationallyEqual memoryProgram false false :=
  (zero_future_iff_noninterference memoryProgram false false).mp memory_fresh_safe

theorem state_fresh_noninterfering :
    ObservationallyEqual stateProgram false false := by
  apply valid_observationally_equal stateProgram
    (fun left right => left = false ∧ right = false)
  · intro left right related input leftSecret rightSecret
    rcases related with ⟨rfl, rfl⟩
    simp [stateProgram]
  · exact ⟨rfl, rfl⟩

theorem state_fresh_safe :
    FutureSafe mismatchBudget stateProgram 0 false false :=
  (zero_future_iff_noninterference stateProgram false false).mpr
    state_fresh_noninterfering

theorem reached_states_differ :
    (memoryProgram.step false () false).1 = false ∧
      (memoryProgram.step false () true).1 = true := by
  decide +kernel

theorem live_transition_fails :
    ¬ TransitionSafe mismatchBudget oldRelation stateProgram id := by
  intro safe
  have contradiction := safe 0 false true rfl [((), false, true)]
  simp [GoodSuffix, mismatchBudget, stateProgram] at contradiction

end ZeroExample

#print axioms adaptive_safe
#print axioms infinite_adaptive_safe
#print axioms certified_pair_trace_projections
#print axioms zero_good_trace_iff
#print axioms certified_core_has_zero_budget
#print axioms zero_future_iff_noninterference
#print axioms zero_transition_iff_original
#print axioms transition_safe_iff_certificate
#print axioms composed_transition_safe
#print axioms BudgetExample.old_fresh_safe
#print axioms BudgetExample.old_not_noninterfering
#print axioms BudgetExample.new_fresh_safe
#print axioms BudgetExample.depleted_pair_reachable
#print axioms BudgetExample.reachable_migration_unsafe
#print axioms BudgetExample.live_transition_fails
#print axioms BudgetExample.harmless_live_safe
#print axioms BudgetExample.arbitrary_d1_one_leak_safe
#print axioms BudgetExample.branching_trace
#print axioms BudgetExample.branching_decision_breaks_budget
#print axioms BudgetExample.branching_has_no_initial_certificate
#print axioms BudgetExample.constant_true_of_check
#print axioms BudgetExample.first_step_rule_nonempty
#print axioms BudgetExample.firstStepCertificate
#print axioms BudgetExample.arbitrary_d1_with_acceptance_safe
#print axioms BudgetExample.accepted_first_update
#print axioms BudgetExample.accepted_update_changes_behavior
#print axioms BudgetExample.accepted_update_trace
#print axioms ZeroExample.memory_fresh_noninterfering
#print axioms ZeroExample.state_fresh_noninterfering
#print axioms ZeroExample.live_transition_fails

end Kafes.Iliskisel
