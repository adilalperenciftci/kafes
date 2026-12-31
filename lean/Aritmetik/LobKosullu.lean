import Aritmetik.HBLTanik

namespace Kafes.Aritmetik

def HasArithmeticDiagonal (checker : PRCode) : Prop :=
  ∀ formula : Formula, formula.Closed → ∃ diagonal : Formula,
    Provable (.implies diagonal
      (.implies (boxedBy checker diagonal) formula)) ∧
    Provable (.implies
      (.implies (boxedBy checker diagonal) formula) diagonal)

theorem lob_if_internal_hbl (checker : PRCode)
    (necessitation : ∀ {formula : Formula}, Provable formula →
      Provable (boxedBy checker formula))
    (distribution : ∀ premise conclusion : Formula,
      Provable (.implies (boxedBy checker (.implies premise conclusion))
        (.implies (boxedBy checker premise) (boxedBy checker conclusion))))
    (internalization : ∀ formula : Formula,
      Provable (.implies (boxedBy checker formula)
        (boxedBy checker (boxedBy checker formula))))
    (diagonal : HasArithmeticDiagonal checker) (formula : Formula)
    (closed : formula.Closed) :
    Provable (.implies (boxedBy checker
      (.implies (boxedBy checker formula) formula))
      (boxedBy checker formula)) := by
  obtain ⟨fixedPoint, forward, backward⟩ := diagonal formula closed
  have boxImplication {premise conclusion : Formula}
      (given : Provable (.implies premise conclusion)) :
      Provable (.implies (boxedBy checker premise)
        (boxedBy checker conclusion)) :=
    provable_mp (distribution premise conclusion) (necessitation given)
  have boxedForward : Provable (.implies (boxedBy checker fixedPoint)
      (boxedBy checker (.implies (boxedBy checker fixedPoint) formula))) :=
    boxImplication forward
  have boxedStep : Provable (.implies (boxedBy checker fixedPoint)
      (.implies (boxedBy checker (boxedBy checker fixedPoint))
        (boxedBy checker formula))) :=
    provable_compose boxedForward
      (distribution (boxedBy checker fixedPoint) formula)
  have boxedToBoxed : Provable (.implies (boxedBy checker fixedPoint)
      (boxedBy checker formula)) :=
    provable_under (internalization fixedPoint) boxedStep
  have reflectionToStep : Provable (.implies
      (.implies (boxedBy checker formula) formula)
      (.implies (boxedBy checker fixedPoint) formula)) :=
    provable_precompose formula boxedToBoxed
  have reflectionToFixed : Provable (.implies
      (.implies (boxedBy checker formula) formula) fixedPoint) :=
    provable_compose reflectionToStep backward
  have boxedReflectionToFixed : Provable (.implies
      (boxedBy checker (.implies (boxedBy checker formula) formula))
      (boxedBy checker fixedPoint)) :=
    boxImplication reflectionToFixed
  exact provable_compose boxedReflectionToFixed boxedToBoxed

theorem reflection_iff_if_internal_hbl (checker : PRCode)
    (necessitation : ∀ {formula : Formula}, Provable formula →
      Provable (boxedBy checker formula))
    (distribution : ∀ premise conclusion : Formula,
      Provable (.implies (boxedBy checker (.implies premise conclusion))
        (.implies (boxedBy checker premise) (boxedBy checker conclusion))))
    (internalization : ∀ formula : Formula,
      Provable (.implies (boxedBy checker formula)
        (boxedBy checker (boxedBy checker formula))))
    (diagonal : HasArithmeticDiagonal checker) (formula : Formula)
    (closed : formula.Closed) :
    Provable (.implies (boxedBy checker formula) formula) ↔
      Provable formula := by
  constructor
  · intro reflection
    have lob := lob_if_internal_hbl checker necessitation distribution
      internalization diagonal formula closed
    have boxedReflection : Provable (boxedBy checker
        (.implies (boxedBy checker formula) formula)) :=
      necessitation reflection
    exact provable_mp reflection (provable_mp lob boxedReflection)
  · intro proven
    exact provable_mp
      (provable_axiom (.weaken formula (boxedBy checker formula))) proven

theorem consistency_unprovable_if_internal_hbl (checker : PRCode)
    (necessitation : ∀ {formula : Formula}, Provable formula →
      Provable (boxedBy checker formula))
    (distribution : ∀ premise conclusion : Formula,
      Provable (.implies (boxedBy checker (.implies premise conclusion))
        (.implies (boxedBy checker premise) (boxedBy checker conclusion))))
    (internalization : ∀ formula : Formula,
      Provable (.implies (boxedBy checker formula)
        (boxedBy checker (boxedBy checker formula))))
    (diagonal : HasArithmeticDiagonal checker) :
    ¬Provable (.implies (boxedBy checker Formula.bottom) Formula.bottom) := by
  intro reflection
  exact consistent
    ((reflection_iff_if_internal_hbl checker necessitation distribution
      internalization diagonal Formula.bottom
      (by intro replacement; rfl)).mp reflection)

theorem consistency_true_if_represents (checker : PRCode)
    (represents : checkerRepresentation checker) :
    (Formula.implies (boxedBy checker Formula.bottom)
      Formula.bottom).TrueInStandard := by
  intro environment implication
  exact consistent ((numeric_provable_iff Formula.bottom).mp
    ((boxedBy_numeric_iff checker Formula.bottom represents environment).mp
      implication))

#print axioms lob_if_internal_hbl
#print axioms reflection_iff_if_internal_hbl
#print axioms consistency_unprovable_if_internal_hbl
#print axioms consistency_true_if_represents

end Kafes.Aritmetik
