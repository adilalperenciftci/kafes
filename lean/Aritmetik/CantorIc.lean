import Aritmetik.CantorIlkel
import Aritmetik.PRGenel
import Aritmetik.PRHesap

namespace Kafes.Aritmetik

def triangularTerm (argument : Term) : Term :=
  .call triangularCode (.cons argument .nil)

def cantorSumTerm (first second : Term) : Term :=
  .call cantorSumCode (.cons first (.cons second .nil))

def cantorPairTerm (first second : Term) : Term :=
  .call cantorPairCode (.cons first (.cons second .nil))

theorem cantorSumCode_terms (first second : Term) :
    Provable (.equal (cantorSumTerm first second) (.add first second)) := by
  let arguments : TermArgs := .cons first (.cons second .nil)
  let projectedSecond : Term := .call (.projection 2 1) arguments
  let projectedFirst : Term := .call (.projection 2 0) arguments
  have composition : Provable (.equal (cantorSumTerm first second)
      (recursiveAddTerm projectedSecond projectedFirst)) := by
    simpa [AxiomCode.formula, cantorSumTerm, cantorSumCode, recursiveAddTerm,
      PRArgs.composed, arguments, projectedSecond, projectedFirst] using
      (provable_axiom (.primitiveComposition recursiveAdd
        (.cons (.projection 2 1) (.cons (.projection 2 0) .nil)) 2 arguments))
  have secondProjection : Provable (.equal projectedSecond second) := by
    simpa [AxiomCode.formula, TermArgs.get, TermArgs.first,
      projectedSecond, arguments] using
      (provable_axiom (.primitiveProjection 2 1 arguments))
  have firstProjection : Provable (.equal projectedFirst first) := by
    simpa [AxiomCode.formula, TermArgs.get, TermArgs.first,
      projectedFirst, arguments] using
      (provable_axiom (.primitiveProjection 2 0 arguments))
  have congruence : Provable (.equal
      (recursiveAddTerm projectedSecond projectedFirst)
      (recursiveAddTerm second first)) := by
    have related : TermwiseProvableEq
        [projectedSecond, projectedFirst] [second, first] :=
      .cons secondProjection (.cons firstProjection .nil)
    simpa [recursiveAddTerm, TermArgs.fromList] using
      (provable_call_congr recursiveAdd related [])
  exact provable_eq_trans (provable_eq_trans composition congruence)
    (recursiveAdd_terms second first)

theorem triangularCode_zero :
    Provable (.equal (triangularTerm .zero) .zero) := by
  have recursion : Provable (.equal (triangularTerm .zero)
      (.call (.zero 0) .nil)) :=
    provable_axiom (.primitiveRecursionZero (.zero 0) triangularStepCode 0 .nil)
  exact provable_eq_trans recursion
    (provable_axiom (.primitiveZero 0 .nil))

def triangularStepTerm (index previous : Term) : Term :=
  .call triangularStepCode (.cons index (.cons previous .nil))

theorem triangularStepCode_terms (index previous : Term) :
    Provable (.equal (triangularStepTerm index previous)
      (.successor (.add previous index))) := by
  let arguments : TermArgs := .cons index (.cons previous .nil)
  let stepSum : PRCode :=
    .composition recursiveAdd
      (.cons (.projection 2 0) (.cons (.projection 2 1) .nil)) 2
  let sumTerm : Term := .call stepSum arguments
  let firstProjection : Term := .call (.projection 2 0) arguments
  let secondProjection : Term := .call (.projection 2 1) arguments
  have outer : Provable (.equal (triangularStepTerm index previous)
      (.call .successor (.cons sumTerm .nil))) := by
    simpa [AxiomCode.formula, triangularStepTerm, triangularStepCode,
      PRArgs.composed, sumTerm, stepSum, arguments] using
      (provable_axiom (.primitiveComposition .successor (.cons stepSum .nil)
        2 arguments))
  have sumExpansion : Provable (.equal sumTerm
      (recursiveAddTerm firstProjection secondProjection)) := by
    simpa [AxiomCode.formula, stepSum, sumTerm, PRArgs.composed,
      recursiveAddTerm, firstProjection, secondProjection, arguments] using
      (provable_axiom (.primitiveComposition recursiveAdd
        (.cons (.projection 2 0) (.cons (.projection 2 1) .nil)) 2 arguments))
  have firstValue : Provable (.equal firstProjection index) := by
    simpa [AxiomCode.formula, TermArgs.get, TermArgs.first,
      firstProjection, arguments] using
      (provable_axiom (.primitiveProjection 2 0 arguments))
  have secondValue : Provable (.equal secondProjection previous) := by
    simpa [AxiomCode.formula, TermArgs.get, TermArgs.first,
      secondProjection, arguments] using
      (provable_axiom (.primitiveProjection 2 1 arguments))
  have argumentsEqual : Provable (.equal
      (recursiveAddTerm firstProjection secondProjection)
      (recursiveAddTerm index previous)) := by
    have related : TermwiseProvableEq
        [firstProjection, secondProjection] [index, previous] :=
      .cons firstValue (.cons secondValue .nil)
    simpa [recursiveAddTerm, TermArgs.fromList] using
      (provable_call_congr recursiveAdd related [])
  have sumValue : Provable (.equal sumTerm (.add previous index)) :=
    provable_eq_trans (provable_eq_trans sumExpansion argumentsEqual)
      (recursiveAdd_terms index previous)
  have successorRule : Provable (.equal
      (.call .successor (.cons sumTerm .nil)) (.successor sumTerm)) :=
    provable_axiom (.primitiveSuccessor (.cons sumTerm .nil))
  exact provable_eq_trans (provable_eq_trans outer successorRule)
    (provable_eq_successor sumValue)

theorem triangularCode_successor (index : Term) :
    Provable (.equal (triangularTerm (.successor index))
      (.successor (.add (triangularTerm index) index))) := by
  have recursion : Provable (.equal (triangularTerm (.successor index))
      (triangularStepTerm index (triangularTerm index))) :=
    provable_axiom (.primitiveRecursionSuccessor (.zero 0)
      triangularStepCode 0 index .nil)
  exact provable_eq_trans recursion
    (triangularStepCode_terms index (triangularTerm index))

theorem cantorPairCode_terms (first second : Term) :
    Provable (.equal (cantorPairTerm first second)
      (.add (triangularTerm (.add first second)) second)) := by
  let arguments : TermArgs := .cons first (.cons second .nil)
  let projectedSecond : Term := .call (.projection 2 1) arguments
  let sumTerm : Term := cantorSumTerm first second
  let triangleTerm : Term := triangularTerm sumTerm
  let nestedCode : PRCode :=
    .composition triangularCode (.cons cantorSumCode .nil) 2
  let nestedTerm : Term := .call nestedCode arguments
  have composition : Provable (.equal (cantorPairTerm first second)
      (recursiveAddTerm projectedSecond nestedTerm)) := by
    simpa [AxiomCode.formula, cantorPairTerm, cantorPairCode,
      recursiveAddTerm, PRArgs.composed, nestedTerm, nestedCode,
      projectedSecond, arguments] using
      (provable_axiom (.primitiveComposition recursiveAdd
        (.cons (.projection 2 1)
          (.cons (.composition triangularCode (.cons cantorSumCode .nil) 2)
            .nil)) 2 arguments))
  have projectedValue : Provable (.equal projectedSecond second) := by
    simpa [AxiomCode.formula, TermArgs.get, TermArgs.first,
      projectedSecond, arguments] using
      (provable_axiom (.primitiveProjection 2 1 arguments))
  have triangleExpansion : Provable (.equal nestedTerm triangleTerm) := by
    simpa [AxiomCode.formula, nestedTerm, nestedCode, triangleTerm,
      triangularTerm, sumTerm, cantorSumTerm, PRArgs.composed,
      arguments] using
      (provable_axiom (.primitiveComposition triangularCode
        (.cons cantorSumCode .nil) 2 arguments))
  have nestedConverted : Provable (.equal
      (recursiveAddTerm projectedSecond nestedTerm)
      (recursiveAddTerm projectedSecond triangleTerm)) := by
    simpa [recursiveAddTerm, TermArgs.fromList] using
      (provable_call_replace recursiveAdd [projectedSecond] [] triangleExpansion)
  have triangleArg : Provable (.equal triangleTerm
      (triangularTerm (.add first second))) := by
    simpa [triangleTerm, triangularTerm, sumTerm, cantorSumTerm,
      TermArgs.fromList] using
      (provable_call_replace triangularCode [] []
        (cantorSumCode_terms first second))
  have related : TermwiseProvableEq
      [projectedSecond, triangleTerm]
      [second, triangularTerm (.add first second)] :=
    .cons projectedValue (.cons triangleArg .nil)
  have congruence : Provable (.equal
      (recursiveAddTerm projectedSecond triangleTerm)
      (recursiveAddTerm second (triangularTerm (.add first second)))) := by
    simpa [recursiveAddTerm, TermArgs.fromList] using
      (provable_call_congr recursiveAdd related [])
  exact provable_eq_trans
    (provable_eq_trans (provable_eq_trans composition nestedConverted) congruence)
    (recursiveAdd_terms second (triangularTerm (.add first second)))

#print axioms cantorSumCode_terms
#print axioms triangularCode_zero
#print axioms triangularCode_successor
#print axioms cantorPairCode_terms

end Kafes.Aritmetik
