import Cekirdek.Kapi

universe u v w z

namespace Kafes

def outputs {State : Type u} {Public : Type v} {Secret : Type w}
    {Output : Type z} (program : Program State Public Secret Output)
    (state : State) : List (Public × Secret) → List Output
  | [] => []
  | (input, hidden) :: rest =>
    let result := program.step state input hidden
    result.2 :: outputs program result.1 rest

def leftInputs {Public : Type v} {Secret : Type w}
    (choices : List (Public × Secret × Secret)) : List (Public × Secret) :=
  choices.map fun ⟨input, left, _⟩ => (input, left)

def rightInputs {Public : Type v} {Secret : Type w}
    (choices : List (Public × Secret × Secret)) : List (Public × Secret) :=
  choices.map fun ⟨input, _, right⟩ => (input, right)

def ObservationallyEqual {State : Type u} {Public : Type v}
    {Secret : Type w} {Output : Type z}
    (program : Program State Public Secret Output) (left right : State) : Prop :=
  ∀ choices : List (Public × Secret × Secret),
    outputs program left (leftInputs choices) =
      outputs program right (rightInputs choices)

theorem valid_observationally_equal {State : Type u} {Public : Type v}
    {Secret : Type w} {Output : Type z}
    (program : Program State Public Secret Output)
    (relation : State → State → Prop) (valid : Valid program relation)
    (left right : State) (related : relation left right) :
    ObservationallyEqual program left right := by
  intro choices
  induction choices generalizing left right with
  | nil => rfl
  | cons head rest inductionHypothesis =>
    rcases head with ⟨input, secretLeft, secretRight⟩
    have oneStep := valid left right related input secretLeft secretRight
    change (program.step left input secretLeft).2 ::
        outputs program (program.step left input secretLeft).1 (leftInputs rest) =
      (program.step right input secretRight).2 ::
        outputs program (program.step right input secretRight).1 (rightInputs rest)
    rw [oneStep.1]
    exact congrArg (List.cons _) (inductionHypothesis _ _ oneStep.2)

theorem observationally_equal_valid {State : Type u} {Public : Type v}
    {Secret : Type w} {Output : Type z}
    (program : Program State Public Secret Output) :
    Valid program (ObservationallyEqual program) := by
  intro left right related input secretLeft secretRight
  constructor
  · have one := related [(input, secretLeft, secretRight)]
    simpa [leftInputs, rightInputs, outputs] using one
  · intro choices
    have many := related ((input, secretLeft, secretRight) :: choices)
    have after :
        (program.step left input secretLeft).2 ::
            outputs program (program.step left input secretLeft).1 (leftInputs choices) =
          (program.step right input secretRight).2 ::
            outputs program (program.step right input secretRight).1 (rightInputs choices) := by
      simpa [leftInputs, rightInputs, outputs] using many
    exact (List.cons.inj after).2

def TransitionSafe {State : Type u} {Public : Type v} {Secret : Type w}
    {Output : Type z} (old : State → State → Prop)
    (newProgram : Program State Public Secret Output)
    (migration : State → State) : Prop :=
  ∀ left right, old left right →
    ObservationallyEqual newProgram (migration left) (migration right)

theorem transition_safe_iff_certificate {State : Type u} {Public : Type v}
    {Secret : Type w} {Output : Type z}
    (old : State → State → Prop)
    (newProgram : Program State Public Secret Output)
    (migration : State → State) :
    TransitionSafe old newProgram migration ↔
      ∃ relation : State → State → Prop,
        Valid newProgram relation ∧
          ∀ left right, old left right →
            relation (migration left) (migration right) := by
  constructor
  · intro safe
    exact ⟨ObservationallyEqual newProgram,
      observationally_equal_valid newProgram, safe⟩
  · rintro ⟨relation, valid, bridge⟩ left right related
    exact valid_observationally_equal newProgram relation valid
      _ _ (bridge left right related)

theorem bridge_composition {State : Type u}
    (first second third : State → State → Prop)
    (firstMigration secondMigration : State → State)
    (firstBridge : ∀ left right, first left right →
      second (firstMigration left) (firstMigration right))
    (secondBridge : ∀ left right, second left right →
      third (secondMigration left) (secondMigration right)) :
    ∀ left right, first left right →
      third (secondMigration (firstMigration left))
        (secondMigration (firstMigration right)) := by
  intro left right related
  exact secondBridge _ _ (firstBridge left right related)

theorem composed_transition_safe {State : Type u} {Public : Type v}
    {Secret : Type w} {Output : Type z}
    (first second third : State → State → Prop)
    (finalProgram : Program State Public Secret Output)
    (finalValid : Valid finalProgram third)
    (firstMigration secondMigration : State → State)
    (firstBridge : ∀ left right, first left right →
      second (firstMigration left) (firstMigration right))
    (secondBridge : ∀ left right, second left right →
      third (secondMigration left) (secondMigration right)) :
    TransitionSafe first finalProgram
      (secondMigration ∘ firstMigration) := by
  intro left right related
  exact valid_observationally_equal finalProgram third finalValid _ _
    (bridge_composition first second third firstMigration secondMigration
      firstBridge secondBridge left right related)

end Kafes
