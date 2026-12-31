import Init

universe u v w z

namespace Kafes

structure Program (State : Type u) (Public : Type v) (Secret : Type w)
    (Output : Type z) where
  step : State → Public → Secret → State × Output

def Valid {State : Type u} {Public : Type v} {Secret : Type w}
    {Output : Type z} (program : Program State Public Secret Output)
    (relation : State → State → Prop) : Prop :=
  ∀ left right, relation left right → ∀ input secretLeft secretRight,
    (program.step left input secretLeft).2 =
        (program.step right input secretRight).2 ∧
      relation (program.step left input secretLeft).1
        (program.step right input secretRight).1

structure Description (State : Type u) (Public : Type v) (Secret : Type w)
    (Output : Type z) where
  program : Program State Public Secret Output
  relation : State → State → Prop

structure Payload (State : Type u) (Public : Type v) (Secret : Type w)
    (Output : Type z) where
  target : Description State Public Secret Output
  migrate : State → State

def Bridge {State : Type u} {Public : Type v} {Secret : Type w}
    {Output : Type z} (old : Description State Public Secret Output)
    (payload : Payload State Public Secret Output) : Prop :=
  ∀ left right, old.relation left right →
    payload.target.relation (payload.migrate left) (payload.migrate right)

structure Verifier (State : Type u) (Public : Type v) (Secret : Type w)
    (Output : Type z) where
  check : Description State Public Secret Output →
    Payload State Public Secret Output → Bool
  sound : ∀ old payload, check old payload = true →
    Valid payload.target.program payload.target.relation ∧ Bridge old payload

structure Proposal (State : Type u) (Public : Type v) (Secret : Type w)
    (Output : Type z) where
  payload : Payload State Public Secret Output
  newVerifier : Option (Verifier State Public Secret Output)

structure Version (State : Type u) (Public : Type v) (Secret : Type w)
    (Output : Type z) where
  description : Description State Public Secret Output
  valid : Valid description.program description.relation
  verifier : Verifier State Public Secret Output

def decision {State : Type u} {Public : Type v} {Secret : Type w}
    {Output : Type z} (version : Version State Public Secret Output)
    (proposal : Proposal State Public Secret Output) : Bool :=
  version.verifier.check version.description proposal.payload

def promote {State : Type u} {Public : Type v} {Secret : Type w}
    {Output : Type z} (version : Version State Public Secret Output)
    (proposal : Proposal State Public Secret Output) :
    Version State Public Secret Output :=
  if accepted : decision version proposal = true then
    { description := proposal.payload.target
      valid := (version.verifier.sound version.description proposal.payload accepted).1
      verifier := proposal.newVerifier.getD version.verifier }
  else version

def movedState {State : Type u} {Public : Type v} {Secret : Type w}
    {Output : Type z} (version : Version State Public Secret Output)
    (proposal : Proposal State Public Secret Output) (state : State) : State :=
  if decision version proposal then proposal.payload.migrate state else state

theorem promote_related {State : Type u} {Public : Type v} {Secret : Type w}
    {Output : Type z} (version : Version State Public Secret Output)
    (proposal : Proposal State Public Secret Output) (left right : State)
    (related : version.description.relation left right) :
    (promote version proposal).description.relation
      (movedState version proposal left) (movedState version proposal right) := by
  by_cases accepted : decision version proposal = true
  · have bridge := (version.verifier.sound version.description proposal.payload accepted).2
    simpa [promote, movedState, accepted] using bridge left right related
  · simpa [promote, movedState, accepted] using related

def run {State : Type u} {Public : Type v} {Secret : Type w}
    {Output : Type z} (steps : Nat)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (secretInput : Nat → Secret)
    (version : Version State Public Secret Output) (state : State)
    (history : List (Bool × Output)) (offset : Nat) : List (Bool × Output) :=
  match steps with
  | 0 => history
  | next + 1 =>
    let proposal := attacker history
    let updated := promote version proposal
    let migrated := movedState version proposal state
    let result := updated.description.program.step migrated
      (publicInput offset) (secretInput offset)
    run next attacker publicInput secretInput updated result.1
      (history ++ [(decision version proposal, result.2)]) (offset + 1)

theorem run_noninterference {State : Type u} {Public : Type v}
    {Secret : Type w} {Output : Type z} (steps : Nat)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (leftSecret rightSecret : Nat → Secret)
    (version : Version State Public Secret Output) (left right : State)
    (history : List (Bool × Output)) (offset : Nat)
    (related : version.description.relation left right) :
    run steps attacker publicInput leftSecret version left history offset =
      run steps attacker publicInput rightSecret version right history offset := by
  induction steps generalizing version left right history offset with
  | zero => rfl
  | succ next inductionHypothesis =>
    let proposal := attacker history
    let updated := promote version proposal
    let migratedLeft := movedState version proposal left
    let migratedRight := movedState version proposal right
    have moved : updated.description.relation migratedLeft migratedRight :=
      promote_related version proposal left right related
    have outputAndStates := updated.valid migratedLeft migratedRight moved
      (publicInput offset) (leftSecret offset) (rightSecret offset)
    have sameOutput := outputAndStates.1
    have nextRelated := outputAndStates.2
    change run next attacker publicInput leftSecret updated
        (updated.description.program.step migratedLeft
          (publicInput offset) (leftSecret offset)).1
        (history ++ [(decision version proposal,
          (updated.description.program.step migratedLeft
            (publicInput offset) (leftSecret offset)).2)]) (offset + 1) =
      run next attacker publicInput rightSecret updated
        (updated.description.program.step migratedRight
          (publicInput offset) (rightSecret offset)).1
        (history ++ [(decision version proposal,
          (updated.description.program.step migratedRight
            (publicInput offset) (rightSecret offset)).2)]) (offset + 1)
    rw [← sameOutput]
    exact inductionHypothesis updated _ _ _ (offset + 1) nextRelated

theorem infinite_updates_safe {State : Type u} {Public : Type v}
    {Secret : Type w} {Output : Type z}
    (initial : Version State Public Secret Output) (start : State)
    (initialRelated : initial.description.relation start start)
    (attacker : List (Bool × Output) → Proposal State Public Secret Output)
    (publicInput : Nat → Public) (leftSecret rightSecret : Nat → Secret)
    (steps : Nat) :
    run steps attacker publicInput leftSecret initial start [] 0 =
      run steps attacker publicInput rightSecret initial start [] 0 :=
  run_noninterference steps attacker publicInput leftSecret rightSecret
    initial start start [] 0 initialRelated

end Kafes
