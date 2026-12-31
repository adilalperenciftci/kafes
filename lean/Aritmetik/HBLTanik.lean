import Aritmetik.Zorunluluk

namespace Kafes.Aritmetik

theorem provable_exists_transport (input output : Formula)
    (witness : Term) (closed : (Formula.exists output).Closed)
    (transport : Provable (.universal (.implies input
      (output.instantiate witness)))) :
    Provable (.implies (Formula.exists input) (Formula.exists output)) := by
  let witnessed := output.instantiate witness
  let result := Formula.exists output
  have introduction : Provable (.implies witnessed result) :=
    provable_exists_intro output witness
  have lifted : Provable (.implies (.implies input witnessed)
      (.implies input result)) := by
    have under : Provable (.implies input (.implies witnessed result)) :=
      provable_mp (provable_axiom (.weaken _ input)) introduction
    exact provable_mp (provable_axiom (.distribute input witnessed result)) under
  have universallyLifted : Provable (.universal
      (.implies (.implies input witnessed) (.implies input result))) :=
    provable_universal lifted
  have universallyIntroduced : Provable (.universal (.implies input result)) :=
    provable_mp
      (provable_mp (provable_axiom
        (.universalDistribute (.implies input witnessed)
          (.implies input result))) universallyLifted) transport
  exact existential_elimination closed universallyIntroduced

theorem boxedBy_uniform_witness (checker : PRCode)
    (premise conclusion : Formula) (witness : Term)
    (transport : Provable (.universal (.implies
      (.equal (.call checker (.cons (.bound 0)
        (.cons (compactNumeral premise.code) .nil))) (.successor .zero))
      (.equal (.call checker (.cons witness
        (.cons (compactNumeral conclusion.code) .nil))) (.successor .zero))))) :
    Provable (.implies (boxedBy checker premise) (boxedBy checker conclusion)) := by
  let input : Formula := .equal
    (.call checker (.cons (.bound 0)
      (.cons (compactNumeral premise.code) .nil))) (.successor .zero)
  let output : Formula := .equal
    (.call checker (.cons (.bound 0)
      (.cons (compactNumeral conclusion.code) .nil))) (.successor .zero)
  have instantiated : output.instantiate witness =
      .equal (.call checker (.cons witness
        (.cons (compactNumeral conclusion.code) .nil))) (.successor .zero) := by
    simp [output, Formula.instantiate, Formula.substitute, Term.substitute,
      TermArgs.substitute, atZero, compactNumeral_substitute]
  change Provable (.implies (Formula.exists input) (Formula.exists output))
  apply provable_exists_transport input output witness
    (by simpa only [output, boxedBy] using boxedBy_closed checker conclusion)
  simpa only [input, instantiated] using transport

theorem boxedBy_hbl3_if_uniform (checker reifier : PRCode)
    (formula : Formula)
    (uniform : Provable (.universal (.implies
      (.equal (.call checker (.cons (.bound 0)
        (.cons (compactNumeral formula.code) .nil))) (.successor .zero))
      (.equal (.call checker (.cons
        (.call reifier (.cons (.bound 0) .nil))
        (.cons (compactNumeral (boxedBy checker formula).code) .nil)))
          (.successor .zero))))) :
    Provable (.implies (boxedBy checker formula)
      (boxedBy checker (boxedBy checker formula))) :=
  boxedBy_uniform_witness checker formula (boxedBy checker formula)
    (.call reifier (.cons (.bound 0) .nil)) uniform

#print axioms provable_exists_transport
#print axioms boxedBy_uniform_witness
#print axioms boxedBy_hbl3_if_uniform

end Kafes.Aritmetik
