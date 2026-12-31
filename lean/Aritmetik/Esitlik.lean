import Aritmetik.Niceleyici
import Aritmetik.Kosegen

namespace Kafes.Aritmetik

theorem provable_eq_trans_rule (first middle last : Term) :
    Provable (.implies (.equal middle last)
      (.implies (.equal first middle) (.equal first last))) := by
  let template : Formula := .equal first.shift (.bound 0)
  have instantiatedFirst : template.instantiate middle = .equal first middle := by
    simp [template, Formula.instantiate, Formula.substitute, Term.substitute,
      Term.shift_instantiate, atZero]
  have instantiatedLast : template.instantiate last = .equal first last := by
    simp [template, Formula.instantiate, Formula.substitute, Term.substitute,
      Term.shift_instantiate, atZero]
  simpa only [AxiomCode.formula, instantiatedFirst, instantiatedLast] using
    (provable_axiom (.equalitySubstitution template middle last))

theorem provable_eq_trans {first middle last : Term}
    (firstMiddle : Provable (.equal first middle))
    (middleLast : Provable (.equal middle last)) :
    Provable (.equal first last) :=
  provable_mp (provable_mp (provable_eq_trans_rule first middle last) middleLast)
    firstMiddle

theorem provable_eq_symm {first second : Term}
    (given : Provable (.equal first second)) :
    Provable (.equal second first) := by
  let template : Formula := .equal (.bound 0) first.shift
  have instantiatedFirst : template.instantiate first = .equal first first := by
    simp [template, Formula.instantiate, Formula.substitute, Term.substitute,
      Term.shift_instantiate, atZero]
  have instantiatedSecond : template.instantiate second = .equal second first := by
    simp [template, Formula.instantiate, Formula.substitute, Term.substitute,
      Term.shift_instantiate, atZero]
  have substitution : Provable
      (.implies (.equal first second)
        (.implies (.equal first first) (.equal second first))) := by
    simpa only [AxiomCode.formula, instantiatedFirst, instantiatedSecond] using
      (provable_axiom (.equalitySubstitution template first second))
  exact provable_mp
    (provable_mp substitution given) (provable_axiom (.equalityReflexive first))

theorem provable_eq_successor_rule (first second : Term) :
    Provable (.implies (.equal first second)
      (.equal (.successor first) (.successor second))) := by
  let template : Formula :=
    .equal (.successor first.shift) (.successor (.bound 0))
  have instantiatedFirst : template.instantiate first =
      .equal (.successor first) (.successor first) := by
    simp [template, Formula.instantiate, Formula.substitute, Term.substitute,
      Term.shift_instantiate, atZero]
  have instantiatedSecond : template.instantiate second =
      .equal (.successor first) (.successor second) := by
    simp [template, Formula.instantiate, Formula.substitute, Term.substitute,
      Term.shift_instantiate, atZero]
  have substitution : Provable
      (.implies (.equal first second)
        (.implies (.equal (.successor first) (.successor first))
          (.equal (.successor first) (.successor second)))) := by
    simpa only [AxiomCode.formula, instantiatedFirst, instantiatedSecond] using
      (provable_axiom (.equalitySubstitution template first second))
  have reflexiveUnder : Provable
      (.implies (.equal first second)
        (.equal (.successor first) (.successor first))) :=
    provable_mp (provable_axiom (.weaken _ (.equal first second)))
      (provable_axiom (.equalityReflexive (.successor first)))
  exact provable_under reflexiveUnder substitution

theorem provable_eq_successor {first second : Term}
    (given : Provable (.equal first second)) :
    Provable (.equal (.successor first) (.successor second)) :=
  provable_mp (provable_eq_successor_rule first second) given

#print axioms provable_eq_trans
#print axioms provable_eq_trans_rule
#print axioms provable_eq_symm
#print axioms provable_eq_successor
#print axioms provable_eq_successor_rule

end Kafes.Aritmetik
