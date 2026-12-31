import Aritmetik.LobKosullu

namespace Kafes.Aritmetik

def HasBoxDiagonal (box : Formula → Formula) : Prop :=
  ∀ formula : Formula, formula.Closed → ∃ fixedPoint : Formula,
    Provable (.implies fixedPoint (.implies (box fixedPoint) formula)) ∧
    Provable (.implies (.implies (box fixedPoint) formula) fixedPoint)

theorem lob_of_box_hbl (box : Formula → Formula)
    (necessitation : ∀ {formula : Formula}, Provable formula →
      Provable (box formula))
    (distribution : ∀ premise conclusion : Formula,
      Provable (.implies (box (.implies premise conclusion))
        (.implies (box premise) (box conclusion))))
    (internalization : ∀ formula : Formula,
      Provable (.implies (box formula) (box (box formula))))
    (diagonal : HasBoxDiagonal box) (formula : Formula)
    (closed : formula.Closed) :
    Provable (.implies (box (.implies (box formula) formula))
      (box formula)) := by
  obtain ⟨fixedPoint, forward, backward⟩ := diagonal formula closed
  have boxImplication {premise conclusion : Formula}
      (given : Provable (.implies premise conclusion)) :
      Provable (.implies (box premise) (box conclusion)) :=
    provable_mp (distribution premise conclusion) (necessitation given)
  have boxedForward : Provable (.implies (box fixedPoint)
      (box (.implies (box fixedPoint) formula))) :=
    boxImplication forward
  have boxedStep : Provable (.implies (box fixedPoint)
      (.implies (box (box fixedPoint)) (box formula))) :=
    provable_compose boxedForward
      (distribution (box fixedPoint) formula)
  have boxedToBoxed : Provable (.implies (box fixedPoint)
      (box formula)) :=
    provable_under (internalization fixedPoint) boxedStep
  have reflectionToStep : Provable (.implies
      (.implies (box formula) formula)
      (.implies (box fixedPoint) formula)) :=
    provable_precompose formula boxedToBoxed
  have reflectionToFixed : Provable (.implies
      (.implies (box formula) formula) fixedPoint) :=
    provable_compose reflectionToStep backward
  have boxedReflectionToFixed : Provable (.implies
      (box (.implies (box formula) formula)) (box fixedPoint)) :=
    boxImplication reflectionToFixed
  exact provable_compose boxedReflectionToFixed boxedToBoxed

theorem reflection_iff_of_box_hbl (box : Formula → Formula)
    (necessitation : ∀ {formula : Formula}, Provable formula →
      Provable (box formula))
    (distribution : ∀ premise conclusion : Formula,
      Provable (.implies (box (.implies premise conclusion))
        (.implies (box premise) (box conclusion))))
    (internalization : ∀ formula : Formula,
      Provable (.implies (box formula) (box (box formula))))
    (diagonal : HasBoxDiagonal box) (formula : Formula)
    (closed : formula.Closed) :
    Provable (.implies (box formula) formula) ↔ Provable formula := by
  constructor
  · intro reflection
    have lob := lob_of_box_hbl box necessitation distribution
      internalization diagonal formula closed
    have boxedReflection : Provable (box (.implies (box formula) formula)) :=
      necessitation reflection
    exact provable_mp reflection (provable_mp lob boxedReflection)
  · intro proved
    exact provable_mp
      (provable_axiom (.weaken formula (box formula))) proved

theorem consistency_unprovable_of_box_hbl (box : Formula → Formula)
    (necessitation : ∀ {formula : Formula}, Provable formula →
      Provable (box formula))
    (distribution : ∀ premise conclusion : Formula,
      Provable (.implies (box (.implies premise conclusion))
        (.implies (box premise) (box conclusion))))
    (internalization : ∀ formula : Formula,
      Provable (.implies (box formula) (box (box formula))))
    (diagonal : HasBoxDiagonal box) :
    ¬Provable (.implies (box Formula.bottom) Formula.bottom) := by
  intro reflection
  exact consistent
    ((reflection_iff_of_box_hbl box necessitation distribution
      internalization diagonal Formula.bottom
      (by intro replacement; rfl)).mp reflection)

end Kafes.Aritmetik
