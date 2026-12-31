import Aritmetik.CantorIc
import Aritmetik.IcCebir
import Aritmetik.CantorIndexKod
import Aritmetik.NiceleyiciKaydir

namespace Kafes.Aritmetik

def cantorIndexTerm (number : Term) : Term :=
  .call cantorIndexCode (.cons number .nil)

def cantorRightTerm (number : Term) : Term :=
  .call cantorRightCode (.cons number .nil)

def cantorLeftTerm (number : Term) : Term :=
  .call cantorLeftCode (.cons number .nil)

def natSubTerm (first second : Term) : Term :=
  .call natSubCode (.cons first (.cons second .nil))

def predecessorTerm (number : Term) : Term :=
  .call predecessorCode (.cons number .nil)

def differenceTerm (counter parameter : Term) : Term :=
  .call differenceCode (.cons counter (.cons parameter .nil))

def subtractStepTerm (counter previous parameter : Term) : Term :=
  .call subtractStepCode
    (.cons counter (.cons previous (.cons parameter .nil)))

def zeroChoiceTerm (condition whenZero whenPositive : Term) : Term :=
  .call zeroChoiceCode
    (.cons condition (.cons whenZero (.cons whenPositive .nil)))

def cantorIndexStepTerm (counter state : Term) : Term :=
  .call cantorIndexStepCode (.cons counter (.cons state .nil))

def indexDifferenceTerm (counter state : Term) : Term :=
  .call indexDifferenceCode (.cons counter (.cons state .nil))

def indexStateSuccTerm (counter state : Term) : Term :=
  .call indexStateSuccCode (.cons counter (.cons state .nil))

def indexCounterSuccTerm (counter state : Term) : Term :=
  .call indexCounterSuccCode (.cons counter (.cons state .nil))

def indexNextTriangleTerm (counter state : Term) : Term :=
  .call indexNextTriangleCode (.cons counter (.cons state .nil))

def cantorIntervalFormula (number : Term) : Formula :=
  .conjoin
    (.equal (natSubTerm (triangularTerm (cantorIndexTerm number)) number)
      .zero)
    (.equal (natSubTerm (.successor number)
      (triangularTerm (.successor (cantorIndexTerm number)))) .zero)

def cantorIntervalBody : Formula := cantorIntervalFormula (.bound 0)

theorem cantorIntervalFormula_correct (number : Term)
    (environment : Nat → Nat) :
    (cantorIntervalFormula number).TrueIn environment ↔
      triangular (cantorIndex (number.value environment)) ≤
        number.value environment ∧
      number.value environment <
        triangular (cantorIndex (number.value environment) + 1) := by
  classical
  simp only [cantorIntervalFormula, Formula.conjoin, Formula.negate,
    Formula.TrueIn, natSubTerm, triangularTerm, cantorIndexTerm,
    Term.value, TermArgs.value, natSubCode_eval, triangularCode_eval,
    cantorIndexCode_eval, Nat.sub_eq_zero_iff_le]
  have upper :
      (number.value environment + 1 ≤
        triangular (cantorIndex (number.value environment) + 1)) ↔
      (number.value environment <
        triangular (cantorIndex (number.value environment) + 1)) := by omega
  rw [← upper]
  constructor
  · intro noCounterexample
    constructor
    · by_contra notLower
      exact noCounterexample (fun lower _ => notLower lower)
    · by_contra notUpper
      exact noCounterexample (fun _ upperBound => notUpper upperBound)
  · intro ⟨lower, upperBound⟩ noCounterexample
    exact noCounterexample lower upperBound

theorem cantorIntervalBody_true : cantorIntervalBody.TrueInStandard := by
  intro environment
  rw [cantorIntervalBody, cantorIntervalFormula_correct]
  exact cantorIndex_interval (environment 0)

theorem provable_conjoin_intro {first second : Formula}
    (left : Provable first) (right : Provable second) :
    Provable (Formula.conjoin first second) := by
  let condition := Formula.implies first second.negate
  have ifCondition : Provable (.implies condition second.negate) :=
    provable_under
      (provable_mp (provable_axiom (.weaken first condition)) left)
      (provable_identity condition)
  have ifDoubleNegation : Provable
      (.implies second.negate.negate condition.negate) :=
    provable_mp (provable_contraposition condition second.negate)
      ifCondition
  simpa [Formula.conjoin, condition, Formula.negate] using
    (provable_mp ifDoubleNegation
      (provable_mp (provable_double_negate_intro second) right))

theorem predecessorTerm_zero :
    Provable (.equal (predecessorTerm .zero) .zero) := by
  have recursion : Provable (.equal (predecessorTerm .zero)
      (.call (.zero 0) .nil)) :=
    provable_axiom (.primitiveRecursionZero (.zero 0) (.projection 2 0) 0 .nil)
  exact provable_eq_trans recursion (provable_axiom (.primitiveZero 0 .nil))

theorem predecessorTerm_successor (number : Term) :
    Provable (.equal (predecessorTerm (.successor number)) number) := by
  let arguments : TermArgs :=
    .cons number (.cons (predecessorTerm number) .nil)
  have recursion : Provable (.equal
      (predecessorTerm (.successor number))
      (.call (.projection 2 0) arguments)) :=
    provable_axiom (.primitiveRecursionSuccessor
      (.zero 0) (.projection 2 0) 0 number .nil)
  exact provable_eq_trans recursion
    (provable_axiom (.primitiveProjection 2 0 arguments))

theorem differenceTerm_zero (parameter : Term) :
    Provable (.equal (differenceTerm .zero parameter) parameter) := by
  let arguments : TermArgs := .cons parameter .nil
  have recursion : Provable (.equal
      (differenceTerm .zero parameter)
      (.call (.projection 1 0) arguments)) :=
    provable_axiom (.primitiveRecursionZero
      (.projection 1 0) subtractStepCode 1 arguments)
  exact provable_eq_trans recursion
    (provable_axiom (.primitiveProjection 1 0 arguments))

theorem differenceTerm_successor (counter parameter : Term) :
    Provable (.equal (differenceTerm (.successor counter) parameter)
      (predecessorTerm (differenceTerm counter parameter))) := by
  let arguments : TermArgs :=
    .cons counter
      (.cons (differenceTerm counter parameter) (.cons parameter .nil))
  let projected : Term := .call (.projection 3 1) arguments
  have recursion : Provable (.equal
      (differenceTerm (.successor counter) parameter)
      (subtractStepTerm counter (differenceTerm counter parameter)
        parameter)) := by
    simpa only [differenceTerm, subtractStepTerm,
      differenceCode, AxiomCode.formula] using
      (provable_axiom (.primitiveRecursionSuccessor
        (.projection 1 0) subtractStepCode 1 counter (.cons parameter .nil)))
  have composition : Provable (.equal
      (subtractStepTerm counter (differenceTerm counter parameter) parameter)
      (predecessorTerm projected)) := by
    simpa [AxiomCode.formula, subtractStepTerm, subtractStepCode,
      predecessorTerm, PRArgs.composed, projected, arguments] using
      (provable_axiom (.primitiveComposition predecessorCode
        (.cons (.projection 3 1) .nil) 3 arguments))
  have projection : Provable (.equal projected
      (differenceTerm counter parameter)) := by
    simpa [AxiomCode.formula, projected, arguments,
      TermArgs.get, TermArgs.first] using
      (provable_axiom (.primitiveProjection 3 1 arguments))
  have converted : Provable (.equal (predecessorTerm projected)
      (predecessorTerm (differenceTerm counter parameter))) := by
    simpa [predecessorTerm, TermArgs.fromList] using
      (provable_call_replace predecessorCode [] [] projection)
  exact provable_eq_trans (provable_eq_trans recursion composition) converted

theorem natSubTerm_difference (first second : Term) :
    Provable (.equal (natSubTerm first second)
      (differenceTerm second first)) := by
  let arguments : TermArgs := .cons first (.cons second .nil)
  let projectedSecond : Term := .call (.projection 2 1) arguments
  let projectedFirst : Term := .call (.projection 2 0) arguments
  have composition : Provable (.equal (natSubTerm first second)
      (differenceTerm projectedSecond projectedFirst)) := by
    simpa [AxiomCode.formula, natSubTerm, natSubCode, differenceTerm,
      PRArgs.composed, projectedSecond, projectedFirst, arguments] using
      (provable_axiom (.primitiveComposition differenceCode
        (.cons (.projection 2 1) (.cons (.projection 2 0) .nil))
        2 arguments))
  have secondProjection : Provable (.equal projectedSecond second) := by
    simpa [AxiomCode.formula, projectedSecond, arguments,
      TermArgs.get, TermArgs.first] using
      (provable_axiom (.primitiveProjection 2 1 arguments))
  have firstProjection : Provable (.equal projectedFirst first) := by
    simpa [AxiomCode.formula, projectedFirst, arguments,
      TermArgs.get, TermArgs.first] using
      (provable_axiom (.primitiveProjection 2 0 arguments))
  have related : TermwiseProvableEq
      [projectedSecond, projectedFirst] [second, first] :=
    .cons secondProjection (.cons firstProjection .nil)
  have converted : Provable (.equal
      (differenceTerm projectedSecond projectedFirst)
      (differenceTerm second first)) := by
    simpa [differenceTerm, TermArgs.fromList] using
      (provable_call_congr differenceCode related [])
  exact provable_eq_trans composition converted

theorem natSubTerm_zero (first : Term) :
    Provable (.equal (natSubTerm first .zero) first) :=
  provable_eq_trans (natSubTerm_difference first .zero)
    (differenceTerm_zero first)

theorem natSubTerm_successor (first second : Term) :
    Provable (.equal (natSubTerm first (.successor second))
      (predecessorTerm (natSubTerm first second))) := by
  have recursion := differenceTerm_successor second first
  have adjusted : Provable (.equal
      (predecessorTerm (differenceTerm second first))
      (predecessorTerm (natSubTerm first second))) := by
    simpa [predecessorTerm, TermArgs.fromList] using
      (provable_call_replace predecessorCode [] []
        (provable_eq_symm (natSubTerm_difference first second)))
  exact provable_eq_trans (natSubTerm_difference first (.successor second))
    (provable_eq_trans recursion adjusted)

def subtractionSuccessorBody : Formula :=
  .equal (natSubTerm (.successor (.bound 1)) (.successor (.bound 0)))
    (natSubTerm (.bound 1) (.bound 0))

theorem subtractionSuccessor_base :
    Provable (subtractionSuccessorBody.instantiate .zero) := by
  let parameter : Term := .bound 0
  have first := natSubTerm_successor (.successor parameter) .zero
  have converted : Provable (.equal
      (predecessorTerm (natSubTerm (.successor parameter) .zero))
      (predecessorTerm (.successor parameter))) := by
    simpa [predecessorTerm, TermArgs.fromList] using
      (provable_call_replace predecessorCode [] []
        (natSubTerm_zero (.successor parameter)))
  have last := provable_eq_symm (natSubTerm_zero parameter)
  simpa [subtractionSuccessorBody, Formula.instantiate,
    Formula.substitute, natSubTerm, Term.substitute,
    TermArgs.substitute, atZero, parameter] using
    (provable_eq_trans (provable_eq_trans
      (provable_eq_trans first converted)
      (predecessorTerm_successor parameter)) last)

theorem subtractionSuccessor_step :
    Provable (.implies subtractionSuccessorBody
      (subtractionSuccessorBody.substitute atSuccessor)) := by
  let parameter : Term := .bound 1
  let counter : Term := .bound 0
  have first : Provable (.equal
      (natSubTerm (.successor parameter) (.successor (.successor counter)))
      (predecessorTerm
        (natSubTerm (.successor parameter) (.successor counter)))) :=
    natSubTerm_successor (.successor parameter) (.successor counter)
  have firstUnder : Provable (.implies subtractionSuccessorBody
      (.equal
        (natSubTerm (.successor parameter) (.successor (.successor counter)))
        (predecessorTerm
          (natSubTerm (.successor parameter) (.successor counter))))) :=
    provable_mp (provable_axiom (.weaken _ subtractionSuccessorBody)) first
  have middleUnder : Provable (.implies subtractionSuccessorBody
      (.equal (predecessorTerm
        (natSubTerm (.successor parameter) (.successor counter)))
        (predecessorTerm (natSubTerm parameter counter)))) := by
    simpa [subtractionSuccessorBody, predecessorTerm,
      Term.substitute, TermArgs.substitute, atZero, parameter,
      counter] using
      (provable_eq_context_rule
        (.call predecessorCode (.cons (.bound 0) .nil))
        (natSubTerm (.successor parameter) (.successor counter))
        (natSubTerm parameter counter))
  have lastUnder : Provable (.implies subtractionSuccessorBody
      (.equal (predecessorTerm (natSubTerm parameter counter))
        (natSubTerm parameter (.successor counter)))) :=
    provable_mp (provable_axiom (.weaken _ subtractionSuccessorBody))
      (provable_eq_symm (natSubTerm_successor parameter counter))
  simpa [subtractionSuccessorBody, Formula.substitute,
    natSubTerm, Term.substitute, TermArgs.substitute, atSuccessor,
    parameter, counter] using
    (provable_eq_trans_under
      (provable_eq_trans_under firstUnder middleUnder) lastUnder)

theorem subtractionSuccessor_universal :
    Provable (.universal (.universal subtractionSuccessorBody)) := by
  have step := provable_universal subtractionSuccessor_step
  have result : Provable (.universal subtractionSuccessorBody) :=
    provable_mp (provable_mp
      (provable_axiom (.induction subtractionSuccessorBody))
      subtractionSuccessor_base) step
  exact provable_universal result

theorem natSubTerm_successor_successor (first second : Term) :
    Provable (.equal
      (natSubTerm (.successor first) (.successor second))
      (natSubTerm first second)) := by
  let innerBody := subtractionSuccessorBody.substitute
    (underBinder (atZero first))
  have outer : Provable (.universal innerBody) :=
    provable_universal_instantiate
      (.universal subtractionSuccessorBody) first
      subtractionSuccessor_universal
  have inner := provable_universal_instantiate innerBody second outer
  simpa [subtractionSuccessorBody, innerBody, Formula.instantiate,
    Formula.substitute, natSubTerm, Term.substitute, TermArgs.substitute,
    Term.shift_instantiate, underBinder, atZero] using inner

def subtractionSelfBody : Formula :=
  .equal (natSubTerm (.bound 0) (.bound 0)) .zero

theorem subtractionSelf_universal :
    Provable (.universal subtractionSelfBody) := by
  have base : Provable (subtractionSelfBody.instantiate .zero) := by
    simpa [subtractionSelfBody, Formula.instantiate,
      Formula.substitute, natSubTerm, Term.substitute,
      TermArgs.substitute, atZero] using (natSubTerm_zero .zero)
  have step : Provable (.implies subtractionSelfBody
      (subtractionSelfBody.substitute atSuccessor)) := by
    let number : Term := .bound 0
    have recurrence : Provable (.equal
        (natSubTerm (.successor number) (.successor number))
        (natSubTerm number number)) :=
      natSubTerm_successor_successor number number
    have under : Provable (.implies subtractionSelfBody
        (.equal (natSubTerm (.successor number) (.successor number))
          (natSubTerm number number))) :=
      provable_mp (provable_axiom (.weaken _ subtractionSelfBody)) recurrence
    simpa [subtractionSelfBody, Formula.substitute,
      natSubTerm, Term.substitute, TermArgs.substitute,
      atSuccessor, number] using
      (provable_eq_trans_under under
        (provable_identity subtractionSelfBody))
  exact provable_mp (provable_mp
    (provable_axiom (.induction subtractionSelfBody)) base)
    (provable_universal step)

theorem natSubTerm_self (number : Term) :
    Provable (.equal (natSubTerm number number) .zero) := by
  simpa [subtractionSelfBody, Formula.instantiate,
    Formula.substitute, natSubTerm, Term.substitute,
    TermArgs.substitute, atZero] using
    (provable_universal_instantiate subtractionSelfBody number
      subtractionSelf_universal)

def subtractionAddBody : Formula :=
  .equal (natSubTerm (.add (.bound 1) (.bound 0)) (.bound 0))
    (.bound 1)

theorem subtractionAdd_base :
    Provable (subtractionAddBody.instantiate .zero) := by
  let parameter : Term := .bound 0
  have adjusted : Provable (.equal
      (natSubTerm (.add parameter .zero) .zero)
      (natSubTerm parameter .zero)) := by
    simpa [natSubTerm, TermArgs.fromList] using
      (provable_call_replace natSubCode [] [.zero]
        (provable_axiom (.additionZero parameter)))
  simpa [subtractionAddBody, Formula.instantiate,
    Formula.substitute, natSubTerm, Term.substitute,
    TermArgs.substitute, atZero, parameter] using
    (provable_eq_trans adjusted (natSubTerm_zero parameter))

theorem subtractionAdd_step :
    Provable (.implies subtractionAddBody
      (subtractionAddBody.substitute atSuccessor)) := by
  let parameter : Term := .bound 1
  let counter : Term := .bound 0
  have adjusted : Provable (.equal
      (natSubTerm (.add parameter (.successor counter))
        (.successor counter))
      (natSubTerm (.successor (.add parameter counter))
        (.successor counter))) := by
    simpa [natSubTerm, TermArgs.fromList] using
      (provable_call_replace natSubCode [] [.successor counter]
        (provable_axiom (.additionSuccessor parameter counter)))
  have adjustedUnder : Provable (.implies subtractionAddBody
      (.equal
        (natSubTerm (.add parameter (.successor counter))
          (.successor counter))
        (natSubTerm (.successor (.add parameter counter))
          (.successor counter)))) :=
    provable_mp (provable_axiom (.weaken _ subtractionAddBody)) adjusted
  have canceledUnder : Provable (.implies subtractionAddBody
      (.equal (natSubTerm (.successor (.add parameter counter))
        (.successor counter))
        (natSubTerm (.add parameter counter) counter))) :=
    provable_mp (provable_axiom (.weaken _ subtractionAddBody))
      (natSubTerm_successor_successor (.add parameter counter) counter)
  simpa [subtractionAddBody, Formula.substitute,
    natSubTerm, Term.substitute, TermArgs.substitute,
    atSuccessor, parameter, counter] using
    (provable_eq_trans_under
      (provable_eq_trans_under adjustedUnder canceledUnder)
      (provable_identity subtractionAddBody))

theorem subtractionAdd_universal :
    Provable (.universal (.universal subtractionAddBody)) := by
  have step := provable_universal subtractionAdd_step
  have result : Provable (.universal subtractionAddBody) :=
    provable_mp (provable_mp (provable_axiom (.induction subtractionAddBody))
      subtractionAdd_base) step
  exact provable_universal result

theorem natSubTerm_add_right (first second : Term) :
    Provable (.equal (natSubTerm (.add first second) second) first) := by
  let innerBody := subtractionAddBody.substitute
    (underBinder (atZero first))
  have outer : Provable (.universal innerBody) :=
    provable_universal_instantiate (.universal subtractionAddBody) first
      subtractionAdd_universal
  have inner := provable_universal_instantiate innerBody second outer
  simpa [subtractionAddBody, innerBody, Formula.instantiate,
    Formula.substitute, natSubTerm, Term.substitute, TermArgs.substitute,
    Term.shift_instantiate, underBinder, atZero] using inner

theorem natSubTerm_add_left (first second : Term) :
    Provable (.equal (natSubTerm (.add first second) first) second) := by
  have converted : Provable (.equal
      (natSubTerm (.add first second) first)
      (natSubTerm (.add second first) first)) := by
    simpa [natSubTerm, TermArgs.fromList] using
      (provable_call_replace natSubCode [] [first]
        (additionCommutative_terms first second))
  exact provable_eq_trans converted (natSubTerm_add_right second first)

def subtractionAddZeroBody : Formula :=
  .equal (natSubTerm (.bound 1) (.add (.bound 1) (.bound 0))) .zero

theorem subtractionAddZero_base :
    Provable (subtractionAddZeroBody.instantiate .zero) := by
  let parameter : Term := .bound 0
  have converted : Provable (.equal
      (natSubTerm parameter (.add parameter .zero))
      (natSubTerm parameter parameter)) := by
    simpa [natSubTerm, TermArgs.fromList] using
      (provable_call_replace natSubCode [parameter] []
        (provable_axiom (.additionZero parameter)))
  simpa [subtractionAddZeroBody, Formula.instantiate,
    Formula.substitute, natSubTerm, Term.substitute,
    TermArgs.substitute, atZero, parameter] using
    (provable_eq_trans converted (natSubTerm_self parameter))

theorem subtractionAddZero_step :
    Provable (.implies subtractionAddZeroBody
      (subtractionAddZeroBody.substitute atSuccessor)) := by
  let parameter : Term := .bound 1
  let counter : Term := .bound 0
  have adjusted : Provable (.equal
      (natSubTerm parameter (.add parameter (.successor counter)))
      (natSubTerm parameter (.successor (.add parameter counter)))) := by
    simpa [natSubTerm, TermArgs.fromList] using
      (provable_call_replace natSubCode [parameter] []
        (provable_axiom (.additionSuccessor parameter counter)))
  have adjustedUnder : Provable (.implies subtractionAddZeroBody
      (.equal
        (natSubTerm parameter (.add parameter (.successor counter)))
        (natSubTerm parameter (.successor (.add parameter counter))))) :=
    provable_mp (provable_axiom (.weaken _ subtractionAddZeroBody)) adjusted
  have recursionUnder : Provable (.implies subtractionAddZeroBody
      (.equal (natSubTerm parameter (.successor (.add parameter counter)))
        (predecessorTerm
          (natSubTerm parameter (.add parameter counter))))) :=
    provable_mp (provable_axiom (.weaken _ subtractionAddZeroBody))
      (natSubTerm_successor parameter (.add parameter counter))
  have middleUnder : Provable (.implies subtractionAddZeroBody
      (.equal (predecessorTerm
        (natSubTerm parameter (.add parameter counter)))
        (predecessorTerm .zero))) := by
    simpa [subtractionAddZeroBody, predecessorTerm,
      Term.substitute, TermArgs.substitute, atZero,
      parameter, counter] using
      (provable_eq_context_rule
        (.call predecessorCode (.cons (.bound 0) .nil))
        (natSubTerm parameter (.add parameter counter)) .zero)
  have lastUnder : Provable (.implies subtractionAddZeroBody
      (.equal (predecessorTerm .zero) .zero)) :=
    provable_mp (provable_axiom (.weaken _ subtractionAddZeroBody))
      predecessorTerm_zero
  simpa [subtractionAddZeroBody, Formula.substitute,
    natSubTerm, Term.substitute, TermArgs.substitute,
    atSuccessor, parameter, counter] using
    (provable_eq_trans_under
      (provable_eq_trans_under
        (provable_eq_trans_under adjustedUnder recursionUnder) middleUnder)
      lastUnder)

theorem subtractionAddZero_universal :
    Provable (.universal (.universal subtractionAddZeroBody)) := by
  have step := provable_universal subtractionAddZero_step
  have result : Provable (.universal subtractionAddZeroBody) :=
    provable_mp (provable_mp
      (provable_axiom (.induction subtractionAddZeroBody))
      subtractionAddZero_base) step
  exact provable_universal result

theorem natSubTerm_add_zero (first second : Term) :
    Provable (.equal (natSubTerm first (.add first second)) .zero) := by
  let innerBody := subtractionAddZeroBody.substitute
    (underBinder (atZero first))
  have outer : Provable (.universal innerBody) :=
    provable_universal_instantiate (.universal subtractionAddZeroBody)
      first subtractionAddZero_universal
  have inner := provable_universal_instantiate innerBody second outer
  simpa [subtractionAddZeroBody, innerBody, Formula.instantiate,
    Formula.substitute, natSubTerm, Term.substitute, TermArgs.substitute,
    Term.shift_instantiate, underBinder, atZero] using inner

theorem additionAssociative_terms (first second third : Term) :
    Provable (.equal (.add (.add first second) third)
      (.add first (.add second third))) := by
  have firstStep := provable_universal_instantiate
    (.universal (.universal additionAssociativeBody))
    first additionAssociative_universal
  have secondStep := provable_universal_instantiate _ second firstStep
  have thirdStep := provable_universal_instantiate _ third secondStep
  simpa [additionAssociativeBody, Formula.instantiate,
    Formula.substitute, Term.substitute, TermArgs.substitute,
    Term.shift_substitute, Term.shift_instantiate,
    underBinder, atZero] using thirdStep

theorem cantorRightTerm_terms (number : Term) :
    Provable (.equal (cantorRightTerm number)
      (natSubTerm number (triangularTerm (cantorIndexTerm number)))) := by
  let arguments : TermArgs := .cons number .nil
  let projected : Term := .call (.projection 1 0) arguments
  let nestedCode : PRCode :=
    .composition triangularCode (.cons cantorIndexCode .nil) 1
  let nestedTerm : Term := .call nestedCode arguments
  have composition : Provable (.equal (cantorRightTerm number)
      (natSubTerm projected nestedTerm)) := by
    simpa [AxiomCode.formula, cantorRightTerm, cantorRightCode,
      natSubTerm, projected, nestedTerm, nestedCode,
      PRArgs.composed, arguments] using
      (provable_axiom (.primitiveComposition natSubCode
        (.cons (.projection 1 0) (.cons nestedCode .nil)) 1 arguments))
  have projection : Provable (.equal projected number) := by
    simpa [AxiomCode.formula, projected, arguments,
      TermArgs.get, TermArgs.first] using
      (provable_axiom (.primitiveProjection 1 0 arguments))
  have nested : Provable (.equal nestedTerm
      (triangularTerm (cantorIndexTerm number))) := by
    simpa [AxiomCode.formula, nestedTerm, nestedCode,
      triangularTerm, cantorIndexTerm, PRArgs.composed,
      arguments] using
      (provable_axiom (.primitiveComposition triangularCode
        (.cons cantorIndexCode .nil) 1 arguments))
  have related : TermwiseProvableEq
      [projected, nestedTerm]
      [number, triangularTerm (cantorIndexTerm number)] :=
    .cons projection (.cons nested .nil)
  have converted : Provable (.equal (natSubTerm projected nestedTerm)
      (natSubTerm number (triangularTerm (cantorIndexTerm number)))) := by
    simpa [natSubTerm, TermArgs.fromList] using
      (provable_call_congr natSubCode related [])
  exact provable_eq_trans composition converted

theorem cantorLeftTerm_terms (number : Term) :
    Provable (.equal (cantorLeftTerm number)
      (natSubTerm (cantorIndexTerm number) (cantorRightTerm number))) := by
  simpa [AxiomCode.formula, cantorLeftTerm, cantorLeftCode,
    natSubTerm, cantorIndexTerm, cantorRightTerm, PRArgs.composed] using
    (provable_axiom (.primitiveComposition natSubCode
      (.cons cantorIndexCode (.cons cantorRightCode .nil))
      1 (.cons number .nil)))

theorem cantorRightTerm_pair_of_index (first second : Term)
    (index : Provable (.equal
      (cantorIndexTerm (cantorPairTerm first second)) (.add first second))) :
    Provable (.equal (cantorRightTerm (cantorPairTerm first second))
      second) := by
  let paired := cantorPairTerm first second
  let total : Term := .add first second
  let triangle : Term := triangularTerm total
  have triangleConverted : Provable (.equal
      (triangularTerm (cantorIndexTerm paired)) triangle) := by
    simpa [triangle, triangularTerm, TermArgs.fromList] using
      (provable_call_replace triangularCode [] [] index)
  have related : TermwiseProvableEq
      [paired, triangularTerm (cantorIndexTerm paired)]
      [.add triangle second, triangle] :=
    .cons (cantorPairCode_terms first second)
      (.cons triangleConverted .nil)
  have converted : Provable (.equal
      (natSubTerm paired (triangularTerm (cantorIndexTerm paired)))
      (natSubTerm (.add triangle second) triangle)) := by
    simpa [natSubTerm, TermArgs.fromList, triangle, total, paired] using
      (provable_call_congr natSubCode related [])
  exact provable_eq_trans (cantorRightTerm_terms paired)
    (provable_eq_trans converted (natSubTerm_add_left triangle second))

theorem cantorLeftTerm_pair_of_index (first second : Term)
    (index : Provable (.equal
      (cantorIndexTerm (cantorPairTerm first second)) (.add first second))) :
    Provable (.equal (cantorLeftTerm (cantorPairTerm first second))
      first) := by
  let paired := cantorPairTerm first second
  let total : Term := .add first second
  have right := cantorRightTerm_pair_of_index first second index
  have related : TermwiseProvableEq
      [cantorIndexTerm paired, cantorRightTerm paired] [total, second] :=
    .cons index (.cons right .nil)
  have converted : Provable (.equal
      (natSubTerm (cantorIndexTerm paired) (cantorRightTerm paired))
      (natSubTerm total second)) := by
    simpa [natSubTerm, TermArgs.fromList, total, paired] using
      (provable_call_congr natSubCode related [])
  exact provable_eq_trans (cantorLeftTerm_terms paired)
    (provable_eq_trans converted (natSubTerm_add_right first second))

theorem cantorIndexTerm_pair_numerals (first second : Nat) :
    Provable (.equal
      (cantorIndexTerm (cantorPairTerm (numeral first) (numeral second)))
      (.add (numeral first) (numeral second))) := by
  have pairNumeric : Provable (.equal
      (cantorPairTerm (numeral first) (numeral second))
      (numeral (cantorPair first second))) := by
    have calculated := PRCode.provable_numeric cantorPairCode
      cantorPairCode_wellFormed [first, second] (by rfl)
    simpa [cantorPairTerm, TermArgs.numerals, TermArgs.fromList,
      cantorPairCode_eval] using calculated
  have converted : Provable (.equal
      (cantorIndexTerm
        (cantorPairTerm (numeral first) (numeral second)))
      (cantorIndexTerm (numeral (cantorPair first second)))) := by
    simpa [cantorIndexTerm, TermArgs.fromList] using
      (provable_call_replace cantorIndexCode [] [] pairNumeric)
  have indexNumeric : Provable (.equal
      (cantorIndexTerm (numeral (cantorPair first second)))
      (numeral (first + second))) := by
    have calculated := PRCode.provable_numeric cantorIndexCode
      cantorIndexCode_wellFormed [cantorPair first second] (by rfl)
    simpa [cantorIndexTerm, TermArgs.numerals, TermArgs.fromList,
      cantorIndexCode_eval, cantorIndex_pair] using calculated
  exact provable_eq_trans converted
    (provable_eq_trans indexNumeric
      (provable_eq_symm (addition_numerals first second)))

theorem cantorLeftTerm_pair_numerals (first second : Nat) :
    Provable (.equal
      (cantorLeftTerm (cantorPairTerm (numeral first) (numeral second)))
      (numeral first)) :=
  cantorLeftTerm_pair_of_index (numeral first) (numeral second)
    (cantorIndexTerm_pair_numerals first second)

theorem triangularTerm_successor_add (index : Term) :
    Provable (.equal (triangularTerm (.successor index))
      (.add (triangularTerm index) (.successor index))) :=
  provable_eq_trans (triangularCode_successor index)
    (provable_eq_symm
      (provable_axiom (.additionSuccessor (triangularTerm index) index)))

theorem triangularTerm_one :
    Provable (.equal (triangularTerm (.successor .zero))
      (.successor .zero)) := by
  have converted : Provable (.equal
      (.add (triangularTerm .zero) (.successor .zero))
      (.add .zero (.successor .zero))) := by
    simpa [Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context
        (.add (.bound 0) (.successor .zero))
        (triangularTerm .zero) .zero triangularCode_zero)
  exact provable_eq_trans (triangularTerm_successor_add .zero)
    (provable_eq_trans converted (additionLeftZero_terms (.successor .zero)))

theorem cantorIndexTerm_zero :
    Provable (.equal (cantorIndexTerm .zero) .zero) := by
  have recursion : Provable (.equal (cantorIndexTerm .zero)
      (.call (.zero 0) .nil)) :=
    provable_axiom (.primitiveRecursionZero (.zero 0) cantorIndexStepCode 0 .nil)
  exact provable_eq_trans recursion (provable_axiom (.primitiveZero 0 .nil))

theorem cantorIntervalBody_base :
    Provable (cantorIntervalBody.instantiate .zero) := by
  let index := cantorIndexTerm .zero
  have triangleAtZero : Provable (.equal (triangularTerm index) .zero) := by
    have changed : Provable (.equal
        (triangularTerm index) (triangularTerm .zero)) := by
      simpa [triangularTerm, TermArgs.fromList] using
        (provable_call_replace triangularCode [] [] cantorIndexTerm_zero)
    exact provable_eq_trans changed triangularCode_zero
  have triangleAtOne : Provable (.equal
      (triangularTerm (.successor index)) (.successor .zero)) := by
    have changed : Provable (.equal
        (triangularTerm (.successor index))
        (triangularTerm (.successor .zero))) := by
      simpa [triangularTerm, TermArgs.fromList] using
        (provable_call_replace triangularCode [] []
          (provable_eq_successor cantorIndexTerm_zero))
    exact provable_eq_trans changed triangularTerm_one
  have lower : Provable (.equal
      (natSubTerm (triangularTerm index) .zero) .zero) :=
    provable_eq_trans (natSubTerm_zero (triangularTerm index))
      triangleAtZero
  have upper : Provable (.equal
      (natSubTerm (.successor .zero)
        (triangularTerm (.successor index))) .zero) := by
    have changed : Provable (.equal
        (natSubTerm (.successor .zero)
          (triangularTerm (.successor index)))
        (natSubTerm (.successor .zero) (.successor .zero))) := by
      simpa [natSubTerm, TermArgs.fromList] using
        (provable_call_replace natSubCode [.successor .zero] [] triangleAtOne)
    exact provable_eq_trans changed (natSubTerm_self (.successor .zero))
  simpa [cantorIntervalBody, cantorIntervalFormula,
    Formula.instantiate, Formula.substitute,
    Formula.conjoin, Formula.negate,
    natSubTerm, triangularTerm, cantorIndexTerm,
    Term.substitute, TermArgs.substitute, atZero, index] using
    (provable_conjoin_intro lower upper)

theorem cantorIndexTerm_successor (number : Term) :
    Provable (.equal (cantorIndexTerm (.successor number))
      (cantorIndexStepTerm number (cantorIndexTerm number))) := by
  simpa only [cantorIndexTerm, cantorIndexStepTerm,
    cantorIndexCode, AxiomCode.formula] using
    (provable_axiom (.primitiveRecursionSuccessor
      (.zero 0) cantorIndexStepCode 0 number .nil))

theorem composeUnaryTwo_successor_terms (index : Nat) (arguments : TermArgs) :
    Provable (.equal
      (.call (composeUnaryTwo .successor (.projection 2 index)) arguments)
      (.successor (arguments.get index))) := by
  let projected : Term := .call (.projection 2 index) arguments
  have composition : Provable (.equal
      (.call (composeUnaryTwo .successor (.projection 2 index)) arguments)
      (.call .successor (.cons projected .nil))) := by
    simpa [composeUnaryTwo, AxiomCode.formula, PRArgs.composed, projected] using
      (provable_axiom (.primitiveComposition .successor
        (.cons (.projection 2 index) .nil) 2 arguments))
  have successor : Provable (.equal
      (.call .successor (.cons projected .nil)) (.successor projected)) :=
    provable_axiom (.primitiveSuccessor (.cons projected .nil))
  have projection : Provable (.equal projected (arguments.get index)) :=
    provable_axiom (.primitiveProjection 2 index arguments)
  exact provable_eq_trans (provable_eq_trans composition successor)
    (provable_eq_successor projection)

theorem indexCounterSuccTerm_terms (counter state : Term) :
    Provable (.equal (indexCounterSuccTerm counter state)
      (.successor counter)) := by
  simpa [indexCounterSuccTerm, indexCounterSuccCode,
    TermArgs.get, TermArgs.first] using
    (composeUnaryTwo_successor_terms 0 (.cons counter (.cons state .nil)))

theorem indexStateSuccTerm_terms (counter state : Term) :
    Provable (.equal (indexStateSuccTerm counter state)
      (.successor state)) := by
  simpa [indexStateSuccTerm, indexStateSuccCode,
    TermArgs.get, TermArgs.first] using
    (composeUnaryTwo_successor_terms 1 (.cons counter (.cons state .nil)))

theorem indexNextTriangleTerm_terms (counter state : Term) :
    Provable (.equal (indexNextTriangleTerm counter state)
      (triangularTerm (.successor state))) := by
  let arguments : TermArgs := .cons counter (.cons state .nil)
  have composition : Provable (.equal (indexNextTriangleTerm counter state)
      (triangularTerm (indexStateSuccTerm counter state))) := by
    simpa [AxiomCode.formula, indexNextTriangleTerm,
      indexNextTriangleCode, composeUnaryTwo,
      indexStateSuccTerm, triangularTerm, PRArgs.composed, arguments] using
      (provable_axiom (.primitiveComposition triangularCode
        (.cons indexStateSuccCode .nil) 2 arguments))
  have converted : Provable (.equal
      (triangularTerm (indexStateSuccTerm counter state))
      (triangularTerm (.successor state))) := by
    simpa [triangularTerm, TermArgs.fromList] using
      (provable_call_replace triangularCode [] []
        (indexStateSuccTerm_terms counter state))
  exact provable_eq_trans composition converted

theorem composeBinaryTwo_terms (outer first second : PRCode)
    (counter state : Term) :
    Provable (.equal
      (.call (composeBinaryTwo outer first second)
        (.cons counter (.cons state .nil)))
      (.call outer (.cons
        (.call first (.cons counter (.cons state .nil)))
        (.cons (.call second (.cons counter (.cons state .nil))) .nil)))) := by
  simpa only [composeBinaryTwo, AxiomCode.formula, PRArgs.composed] using
    (provable_axiom (.primitiveComposition outer
      (.cons first (.cons second .nil)) 2
      (.cons counter (.cons state .nil))))

theorem indexDifferenceTerm_terms (counter state : Term) :
    Provable (.equal (indexDifferenceTerm counter state)
      (.add
        (natSubTerm (.successor counter)
          (triangularTerm (.successor state)))
        (natSubTerm (triangularTerm (.successor state))
          (.successor counter)))) := by
  let arguments : TermArgs := .cons counter (.cons state .nil)
  let firstCode : PRCode :=
    composeBinaryTwo natSubCode indexCounterSuccCode indexNextTriangleCode
  let secondCode : PRCode :=
    composeBinaryTwo natSubCode indexNextTriangleCode indexCounterSuccCode
  let firstTerm : Term := .call firstCode arguments
  let secondTerm : Term := .call secondCode arguments
  let leftSub : Term := natSubTerm (.successor counter)
    (triangularTerm (.successor state))
  let rightSub : Term := natSubTerm (triangularTerm (.successor state))
    (.successor counter)
  have outer : Provable (.equal (indexDifferenceTerm counter state)
      (cantorSumTerm firstTerm secondTerm)) := by
    simpa only [indexDifferenceTerm, indexDifferenceCode, firstCode,
      secondCode, firstTerm, secondTerm, cantorSumTerm,
      composeBinaryTwo, AxiomCode.formula, PRArgs.composed] using
      (provable_axiom (.primitiveComposition cantorSumCode
        (.cons firstCode (.cons secondCode .nil)) 2 arguments))
  have firstExpansion : Provable (.equal firstTerm
      (natSubTerm (indexCounterSuccTerm counter state)
        (indexNextTriangleTerm counter state))) := by
    simpa only [firstTerm, firstCode, arguments, natSubTerm,
      indexCounterSuccTerm, indexNextTriangleTerm] using
      (composeBinaryTwo_terms natSubCode indexCounterSuccCode
        indexNextTriangleCode counter state)
  have secondExpansion : Provable (.equal secondTerm
      (natSubTerm (indexNextTriangleTerm counter state)
        (indexCounterSuccTerm counter state))) := by
    simpa only [secondTerm, secondCode, arguments, natSubTerm,
      indexCounterSuccTerm, indexNextTriangleTerm] using
      (composeBinaryTwo_terms natSubCode indexNextTriangleCode
        indexCounterSuccCode counter state)
  have leftConverted : Provable (.equal
      (natSubTerm (indexCounterSuccTerm counter state)
        (indexNextTriangleTerm counter state)) leftSub) := by
    have related : TermwiseProvableEq
        [indexCounterSuccTerm counter state,
          indexNextTriangleTerm counter state]
        [.successor counter, triangularTerm (.successor state)] :=
      .cons (indexCounterSuccTerm_terms counter state)
        (.cons (indexNextTriangleTerm_terms counter state) .nil)
    simpa [leftSub, natSubTerm, TermArgs.fromList] using
      (provable_call_congr natSubCode related [])
  have rightConverted : Provable (.equal
      (natSubTerm (indexNextTriangleTerm counter state)
        (indexCounterSuccTerm counter state)) rightSub) := by
    have related : TermwiseProvableEq
        [indexNextTriangleTerm counter state,
          indexCounterSuccTerm counter state]
        [triangularTerm (.successor state), .successor counter] :=
      .cons (indexNextTriangleTerm_terms counter state)
        (.cons (indexCounterSuccTerm_terms counter state) .nil)
    simpa [rightSub, natSubTerm, TermArgs.fromList] using
      (provable_call_congr natSubCode related [])
  have converted : Provable (.equal
      (cantorSumTerm firstTerm secondTerm)
      (cantorSumTerm leftSub rightSub)) := by
    have related : TermwiseProvableEq
        [firstTerm, secondTerm] [leftSub, rightSub] :=
      .cons (provable_eq_trans firstExpansion leftConverted)
        (.cons (provable_eq_trans secondExpansion rightConverted) .nil)
    simpa [cantorSumTerm, TermArgs.fromList] using
      (provable_call_congr cantorSumCode related [])
  exact provable_eq_trans (provable_eq_trans outer converted)
    (cantorSumCode_terms leftSub rightSub)

theorem provable_add_first (first second third : Term)
    (given : Provable (.equal first third)) :
    Provable (.equal (.add first second) (.add third second)) := by
  simpa [Term.substitute, Term.shift_instantiate, atZero] using
    (provable_eq_context (.add (.bound 0) second.shift) first third given)

theorem indexDifferenceTerm_of_boundary (counter state : Term)
    (boundary : Provable (.equal (.successor counter)
      (triangularTerm (.successor state)))) :
    Provable (.equal (indexDifferenceTerm counter state) .zero) := by
  let successor : Term := .successor counter
  let triangle := triangularTerm (.successor state)
  let leftSub := natSubTerm successor triangle
  let rightSub := natSubTerm triangle successor
  have leftConverted : Provable (.equal leftSub .zero) := by
    have replaced : Provable (.equal leftSub (natSubTerm triangle triangle)) := by
      simpa [leftSub, natSubTerm, TermArgs.fromList] using
        (provable_call_replace natSubCode [] [triangle] boundary)
    exact provable_eq_trans replaced (natSubTerm_self triangle)
  have rightConverted : Provable (.equal rightSub .zero) := by
    have replaced : Provable (.equal rightSub (natSubTerm triangle triangle)) := by
      simpa [rightSub, natSubTerm, TermArgs.fromList] using
        (provable_call_replace natSubCode [triangle] [] boundary)
    exact provable_eq_trans replaced (natSubTerm_self triangle)
  have sumConverted : Provable (.equal (.add leftSub rightSub)
      (.add .zero .zero)) :=
    provable_eq_trans (provable_add_first leftSub rightSub .zero leftConverted)
      (provable_add_second .zero rightSub .zero rightConverted)
  exact provable_eq_trans (indexDifferenceTerm_terms counter state)
    (provable_eq_trans sumConverted
      (provable_axiom (.additionZero .zero)))

theorem triangularTerm_next_of_offsets
    (counter state remainder leftover : Term)
    (counterShape : Provable (.equal counter
      (.add (triangularTerm state) remainder)))
    (stateShape : Provable (.equal state (.add remainder leftover))) :
    Provable (.equal (triangularTerm (.successor state))
      (.add (.successor counter) leftover)) := by
  let triangleNow := triangularTerm state
  let nextNumber : Term := .successor counter
  let remainderNext : Term := .successor remainder
  have stateNext : Provable (.equal (.successor state)
      (.add remainderNext leftover)) :=
    provable_eq_trans (provable_eq_successor stateShape)
      (provable_eq_symm (additionSuccessorLeft_terms remainder leftover))
  have adjusted : Provable (.equal
      (.add triangleNow (.successor state))
      (.add triangleNow (.add remainderNext leftover))) :=
    provable_add_second triangleNow (.successor state)
      (.add remainderNext leftover) stateNext
  have combined : Provable (.equal
      (.add triangleNow remainderNext) nextNumber) :=
    provable_eq_trans
      (provable_axiom (.additionSuccessor triangleNow remainder))
      (provable_eq_successor (provable_eq_symm counterShape))
  have adjustedNext : Provable (.equal
      (.add (.add triangleNow remainderNext) leftover)
      (.add nextNumber leftover)) :=
    provable_add_first (.add triangleNow remainderNext) leftover
      nextNumber combined
  exact provable_eq_trans (triangularTerm_successor_add state)
    (provable_eq_trans adjusted
      (provable_eq_trans
        (provable_eq_symm
          (additionAssociative_terms triangleNow remainderNext leftover))
        adjustedNext))

theorem indexDifferenceTerm_of_offsets
    (counter state remainder leftover : Term)
    (counterShape : Provable (.equal counter
      (.add (triangularTerm state) remainder)))
    (stateShape : Provable (.equal state (.add remainder leftover))) :
    Provable (.equal (indexDifferenceTerm counter state) leftover) := by
  let nextNumber : Term := .successor counter
  let triangleNext := triangularTerm (.successor state)
  have nextShape : Provable (.equal triangleNext
      (.add nextNumber leftover)) :=
    triangularTerm_next_of_offsets counter state remainder leftover
      counterShape stateShape
  have leftZero : Provable (.equal
      (natSubTerm nextNumber triangleNext) .zero) := by
    have changed : Provable (.equal
        (natSubTerm nextNumber triangleNext)
        (natSubTerm nextNumber (.add nextNumber leftover))) := by
      simpa [natSubTerm, TermArgs.fromList] using
        (provable_call_replace natSubCode [nextNumber] [] nextShape)
    exact provable_eq_trans changed (natSubTerm_add_zero nextNumber leftover)
  have rightValue : Provable (.equal
      (natSubTerm triangleNext nextNumber) leftover) := by
    have changed : Provable (.equal
        (natSubTerm triangleNext nextNumber)
        (natSubTerm (.add nextNumber leftover) nextNumber)) := by
      simpa [natSubTerm, TermArgs.fromList] using
        (provable_call_replace natSubCode [] [nextNumber] nextShape)
    exact provable_eq_trans changed (natSubTerm_add_left nextNumber leftover)
  have combined : Provable (.equal
      (.add (natSubTerm nextNumber triangleNext)
        (natSubTerm triangleNext nextNumber))
      (.add .zero leftover)) :=
    provable_eq_trans
      (provable_add_first _ _ .zero leftZero)
      (provable_add_second .zero _ leftover rightValue)
  exact provable_eq_trans (indexDifferenceTerm_terms counter state)
    (provable_eq_trans combined (additionLeftZero_terms leftover))

theorem indexDifferenceTerm_pair_terms (first second : Term) :
    Provable (.equal
      (indexDifferenceTerm (cantorPairTerm first second)
        (.add first second)) first) :=
  indexDifferenceTerm_of_offsets (cantorPairTerm first second)
    (.add first second) second first
    (cantorPairCode_terms first second)
    (additionCommutative_terms first second)

theorem cantorPair_candidate_interval (first second : Term) :
    Provable (Formula.conjoin
      (.equal
        (natSubTerm (triangularTerm (.add first second))
          (cantorPairTerm first second)) .zero)
      (.equal
        (natSubTerm (.successor (cantorPairTerm first second))
          (triangularTerm (.successor (.add first second)))) .zero)) := by
  let paired := cantorPairTerm first second
  let total : Term := .add first second
  let triangle := triangularTerm total
  have pairShape := cantorPairCode_terms first second
  have lower : Provable (.equal (natSubTerm triangle paired) .zero) := by
    have adjusted : Provable (.equal
        (natSubTerm triangle paired)
        (natSubTerm triangle (.add triangle second))) := by
      simpa [natSubTerm, TermArgs.fromList, paired, triangle, total] using
        (provable_call_replace natSubCode [triangle] [] pairShape)
    exact provable_eq_trans adjusted (natSubTerm_add_zero triangle second)
  have upper : Provable (.equal
      (natSubTerm (.successor paired)
        (triangularTerm (.successor total))) .zero) := by
    have nextShape : Provable (.equal
        (triangularTerm (.successor total))
        (.add (.successor paired) first)) :=
      triangularTerm_next_of_offsets paired total second first pairShape
        (additionCommutative_terms first second)
    have adjusted : Provable (.equal
        (natSubTerm (.successor paired)
          (triangularTerm (.successor total)))
        (natSubTerm (.successor paired)
          (.add (.successor paired) first))) := by
      simpa [natSubTerm, TermArgs.fromList] using
        (provable_call_replace natSubCode [.successor paired] [] nextShape)
    exact provable_eq_trans adjusted
      (natSubTerm_add_zero (.successor paired) first)
  exact provable_conjoin_intro lower upper

theorem cantorIndexStepTerm_terms (counter state : Term) :
    Provable (.equal (cantorIndexStepTerm counter state)
      (zeroChoiceTerm (indexDifferenceTerm counter state)
        (indexStateSuccTerm counter state) state)) := by
  let arguments : TermArgs := .cons counter (.cons state .nil)
  let projectedState : Term := .call (.projection 2 1) arguments
  have composition : Provable (.equal (cantorIndexStepTerm counter state)
      (zeroChoiceTerm (indexDifferenceTerm counter state)
        (indexStateSuccTerm counter state) projectedState)) := by
    simpa [AxiomCode.formula, cantorIndexStepTerm,
      cantorIndexStepCode, zeroChoiceTerm,
      indexDifferenceTerm, indexStateSuccTerm, PRArgs.composed,
      projectedState, arguments] using
      (provable_axiom (.primitiveComposition zeroChoiceCode
        (.cons indexDifferenceCode
          (.cons indexStateSuccCode (.cons (.projection 2 1) .nil)))
        2 arguments))
  have projected : Provable (.equal projectedState state) := by
    simpa [AxiomCode.formula, projectedState,
      arguments, TermArgs.get, TermArgs.first] using
      (provable_axiom (.primitiveProjection 2 1 arguments))
  have converted : Provable (.equal
      (zeroChoiceTerm (indexDifferenceTerm counter state)
        (indexStateSuccTerm counter state) projectedState)
      (zeroChoiceTerm (indexDifferenceTerm counter state)
        (indexStateSuccTerm counter state) state)) := by
    simpa [zeroChoiceTerm, TermArgs.fromList] using
      (provable_call_replace zeroChoiceCode
        [indexDifferenceTerm counter state,
          indexStateSuccTerm counter state] [] projected)
  exact provable_eq_trans composition converted

theorem zeroChoiceTerm_zero (whenZero whenPositive : Term) :
    Provable (.equal (zeroChoiceTerm .zero whenZero whenPositive) whenZero) := by
  have recursion : Provable (.equal
      (zeroChoiceTerm .zero whenZero whenPositive)
      (.call (.projection 2 0)
        (.cons whenZero (.cons whenPositive .nil)))) :=
    provable_axiom (.primitiveRecursionZero
      (.projection 2 0) (.projection 4 3) 2
      (.cons whenZero (.cons whenPositive .nil)))
  exact provable_eq_trans recursion
    (provable_axiom (.primitiveProjection 2 0
      (.cons whenZero (.cons whenPositive .nil))))

theorem zeroChoiceTerm_successor (condition whenZero whenPositive : Term) :
    Provable (.equal
      (zeroChoiceTerm (.successor condition) whenZero whenPositive)
      whenPositive) := by
  have recursion : Provable (.equal
      (zeroChoiceTerm (.successor condition) whenZero whenPositive)
      (.call (.projection 4 3)
        (.cons condition
          (.cons (zeroChoiceTerm condition whenZero whenPositive)
            (.cons whenZero (.cons whenPositive .nil)))))) :=
    provable_axiom (.primitiveRecursionSuccessor
      (.projection 2 0) (.projection 4 3) 2 condition
      (.cons whenZero (.cons whenPositive .nil)))
  exact provable_eq_trans recursion
    (provable_axiom (.primitiveProjection 4 3
      (.cons condition
        (.cons (zeroChoiceTerm condition whenZero whenPositive)
          (.cons whenZero (.cons whenPositive .nil))))))

theorem zeroChoiceTerm_of_zero {condition : Term}
    (whenZero whenPositive : Term)
    (given : Provable (.equal condition .zero)) :
    Provable (.equal (zeroChoiceTerm condition whenZero whenPositive)
      whenZero) := by
  have conversion : Provable (.equal
      (zeroChoiceTerm condition whenZero whenPositive)
      (zeroChoiceTerm .zero whenZero whenPositive)) := by
    simpa [zeroChoiceTerm, TermArgs.fromList] using
      (provable_call_replace zeroChoiceCode [] [whenZero, whenPositive] given)
  exact provable_eq_trans conversion
    (zeroChoiceTerm_zero whenZero whenPositive)

theorem zeroChoiceTerm_of_successor {condition : Term}
    (predecessor whenZero whenPositive : Term)
    (given : Provable (.equal condition (.successor predecessor))) :
    Provable (.equal (zeroChoiceTerm condition whenZero whenPositive)
      whenPositive) := by
  have conversion : Provable (.equal
      (zeroChoiceTerm condition whenZero whenPositive)
      (zeroChoiceTerm (.successor predecessor) whenZero whenPositive)) := by
    simpa [zeroChoiceTerm, TermArgs.fromList] using
      (provable_call_replace zeroChoiceCode [] [whenZero, whenPositive] given)
  exact provable_eq_trans conversion
    (zeroChoiceTerm_successor predecessor whenZero whenPositive)

theorem cantorIndexStepTerm_of_zero (counter state : Term)
    (given : Provable (.equal (indexDifferenceTerm counter state) .zero)) :
    Provable (.equal (cantorIndexStepTerm counter state)
      (.successor state)) := by
  exact provable_eq_trans (cantorIndexStepTerm_terms counter state)
    (provable_eq_trans
      (zeroChoiceTerm_of_zero (indexStateSuccTerm counter state)
        state given)
      (indexStateSuccTerm_terms counter state))

theorem cantorIndexStepTerm_of_successor
    (counter state predecessor : Term)
    (given : Provable (.equal (indexDifferenceTerm counter state)
      (.successor predecessor))) :
    Provable (.equal (cantorIndexStepTerm counter state) state) := by
  exact provable_eq_trans (cantorIndexStepTerm_terms counter state)
    (zeroChoiceTerm_of_successor predecessor
      (indexStateSuccTerm counter state) state given)

theorem cantorIndexStepTerm_pair_zero (second : Term) :
    Provable (.equal
      (cantorIndexStepTerm (cantorPairTerm .zero second)
        (.add .zero second))
      (.successor (.add .zero second))) :=
  cantorIndexStepTerm_of_zero (cantorPairTerm .zero second)
    (.add .zero second) (indexDifferenceTerm_pair_terms .zero second)

theorem cantorIndexStepTerm_pair_successor (first second : Term) :
    Provable (.equal
      (cantorIndexStepTerm (cantorPairTerm (.successor first) second)
        (.add (.successor first) second))
      (.add (.successor first) second)) :=
  cantorIndexStepTerm_of_successor
    (cantorPairTerm (.successor first) second)
    (.add (.successor first) second) first
    (indexDifferenceTerm_pair_terms (.successor first) second)

theorem cantorIndexTerm_successor_of_zero (number : Term)
    (given : Provable (.equal
      (indexDifferenceTerm number (cantorIndexTerm number)) .zero)) :
    Provable (.equal (cantorIndexTerm (.successor number))
      (.successor (cantorIndexTerm number))) :=
  provable_eq_trans (cantorIndexTerm_successor number)
    (cantorIndexStepTerm_of_zero number (cantorIndexTerm number) given)

theorem cantorIndexTerm_successor_of_successor (number predecessor : Term)
    (given : Provable (.equal
      (indexDifferenceTerm number (cantorIndexTerm number))
      (.successor predecessor))) :
    Provable (.equal (cantorIndexTerm (.successor number))
      (cantorIndexTerm number)) :=
  provable_eq_trans (cantorIndexTerm_successor number)
    (cantorIndexStepTerm_of_successor number (cantorIndexTerm number)
      predecessor given)

theorem cantorIndexTerm_successor_at_boundary (number : Term)
    (boundary : Provable (.equal (.successor number)
      (triangularTerm (.successor (cantorIndexTerm number))))) :
    Provable (.equal (cantorIndexTerm (.successor number))
      (.successor (cantorIndexTerm number))) :=
  cantorIndexTerm_successor_of_zero number
    (indexDifferenceTerm_of_boundary number (cantorIndexTerm number) boundary)

theorem provable_weaken_under {premise conclusion : Formula}
    (given : Provable conclusion) :
    Provable (.implies premise conclusion) :=
  provable_mp (provable_axiom (.weaken conclusion premise)) given

theorem indexDifferenceTerm_of_boundary_under (counter state : Term) :
    Provable (.implies
      (.equal (.successor counter) (triangularTerm (.successor state)))
      (.equal (indexDifferenceTerm counter state) .zero)) := by
  let successor : Term := .successor counter
  let triangle := triangularTerm (.successor state)
  let premise : Formula := .equal successor triangle
  let leftSub := natSubTerm successor triangle
  let rightSub := natSubTerm triangle successor
  have leftReplaced : Provable (.implies premise
      (.equal leftSub (natSubTerm triangle triangle))) := by
    simpa [premise, leftSub, natSubTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_rule
        (natSubTerm (.bound 0) triangle.shift) successor triangle)
  have rightReplaced : Provable (.implies premise
      (.equal rightSub (natSubTerm triangle triangle))) := by
    simpa [premise, rightSub, natSubTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_rule
        (natSubTerm triangle.shift (.bound 0)) successor triangle)
  have leftZero : Provable (.implies premise (.equal leftSub .zero)) :=
    provable_eq_trans_under leftReplaced
      (provable_weaken_under (natSubTerm_self triangle))
  have rightZero : Provable (.implies premise (.equal rightSub .zero)) :=
    provable_eq_trans_under rightReplaced
      (provable_weaken_under (natSubTerm_self triangle))
  have sumLeft : Provable (.implies premise
      (.equal (.add leftSub rightSub) (.add .zero rightSub))) := by
    simpa [Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (.add (.bound 0) rightSub.shift) leftSub .zero leftZero)
  have sumRight : Provable (.implies premise
      (.equal (.add .zero rightSub) (.add .zero .zero))) := by
    simpa [Term.substitute, atZero] using
      (provable_eq_context_under
        (.add .zero (.bound 0)) rightSub .zero rightZero)
  have sumZero : Provable (.implies premise
      (.equal (.add leftSub rightSub) .zero)) :=
    provable_eq_trans_under (provable_eq_trans_under sumLeft sumRight)
      (provable_weaken_under (provable_axiom (.additionZero .zero)))
  exact provable_eq_trans_under
    (provable_weaken_under (indexDifferenceTerm_terms counter state)) sumZero

theorem zeroChoiceTerm_of_zero_under (condition whenZero whenPositive : Term)
    {premise : Formula}
    (given : Provable (.implies premise (.equal condition .zero))) :
    Provable (.implies premise
      (.equal (zeroChoiceTerm condition whenZero whenPositive) whenZero)) := by
  have replaced : Provable (.implies premise
      (.equal (zeroChoiceTerm condition whenZero whenPositive)
        (zeroChoiceTerm .zero whenZero whenPositive))) := by
    simpa [zeroChoiceTerm, TermArgs.substitute, Term.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (zeroChoiceTerm (.bound 0) whenZero.shift whenPositive.shift)
        condition .zero given)
  exact provable_eq_trans_under replaced
    (provable_weaken_under (zeroChoiceTerm_zero whenZero whenPositive))

theorem zeroChoiceTerm_of_successor_under
    (condition predecessor whenZero whenPositive : Term) {premise : Formula}
    (given : Provable (.implies premise
      (.equal condition (.successor predecessor)))) :
    Provable (.implies premise
      (.equal (zeroChoiceTerm condition whenZero whenPositive) whenPositive)) := by
  have replaced : Provable (.implies premise
      (.equal (zeroChoiceTerm condition whenZero whenPositive)
        (zeroChoiceTerm (.successor predecessor) whenZero whenPositive))) := by
    simpa [zeroChoiceTerm, TermArgs.substitute, Term.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (zeroChoiceTerm (.bound 0) whenZero.shift whenPositive.shift)
        condition (.successor predecessor) given)
  exact provable_eq_trans_under replaced
    (provable_weaken_under
      (zeroChoiceTerm_successor predecessor whenZero whenPositive))

theorem cantorIndexTerm_successor_at_boundary_under (number : Term) :
    Provable (.implies
      (.equal (.successor number)
        (triangularTerm (.successor (cantorIndexTerm number))))
      (.equal (cantorIndexTerm (.successor number))
        (.successor (cantorIndexTerm number)))) := by
  let state := cantorIndexTerm number
  let premise : Formula :=
    .equal (.successor number) (triangularTerm (.successor state))
  have step : Provable (.implies premise
      (.equal (cantorIndexStepTerm number state) (.successor state))) :=
    provable_eq_trans_under
      (provable_weaken_under (cantorIndexStepTerm_terms number state))
      (provable_eq_trans_under
        (zeroChoiceTerm_of_zero_under
          (indexDifferenceTerm number state)
          (indexStateSuccTerm number state) state
          (indexDifferenceTerm_of_boundary_under number state))
        (provable_weaken_under (indexStateSuccTerm_terms number state)))
  simpa only [state, premise] using
    (provable_eq_trans_under
      (provable_weaken_under (cantorIndexTerm_successor number)) step)

theorem cantorIndexTerm_successor_of_successor_under
    (number predecessor : Term) :
    Provable (.implies
      (.equal (indexDifferenceTerm number (cantorIndexTerm number))
        (.successor predecessor))
      (.equal (cantorIndexTerm (.successor number))
        (cantorIndexTerm number))) := by
  let state := cantorIndexTerm number
  let premise : Formula :=
    .equal (indexDifferenceTerm number state) (.successor predecessor)
  have step : Provable (.implies premise
      (.equal (cantorIndexStepTerm number state) state)) :=
    provable_eq_trans_under
      (provable_weaken_under (cantorIndexStepTerm_terms number state))
      (zeroChoiceTerm_of_successor_under
        (indexDifferenceTerm number state) predecessor
        (indexStateSuccTerm number state) state
        (provable_identity premise))
  simpa only [state, premise] using
    (provable_eq_trans_under
      (provable_weaken_under (cantorIndexTerm_successor number)) step)

theorem provable_conjoin_intro_under {premise first second : Formula}
    (left : Provable (.implies premise first))
    (right : Provable (.implies premise second)) :
    Provable (.implies premise (Formula.conjoin first second)) := by
  let condition := Formula.implies first second.negate
  have ifCondition : Provable (.implies first
      (.implies condition second.negate)) :=
    provable_swap (provable_identity condition)
  have negation : Provable (.implies first
      (.implies second.negate.negate condition.negate)) :=
    provable_compose ifCondition
      (provable_contraposition condition second.negate)
  have joined : Provable (.implies first
      (.implies second (Formula.conjoin first second))) := by
    have swapped : Provable (.implies second.negate.negate
        (.implies first condition.negate)) := provable_swap negation
    have lifted : Provable (.implies second
        (.implies first condition.negate)) :=
      provable_compose (provable_double_negate_intro second) swapped
    simpa only [Formula.conjoin, Formula.negate, condition] using
      (provable_swap lifted)
  exact provable_under right (provable_compose left joined)

theorem cantorIntervalFormula_at_boundary_under (number : Term) :
    Provable (.implies
      (.equal (.successor number)
        (triangularTerm (.successor (cantorIndexTerm number))))
      (cantorIntervalFormula (.successor number))) := by
  let state := cantorIndexTerm number
  let current : Term := .successor number
  let triangle := triangularTerm (.successor state)
  let nextTriangle := triangularTerm (.successor (.successor state))
  let nextIndex := cantorIndexTerm current
  let premise : Formula := .equal current triangle
  have indexUnder : Provable (.implies premise
      (.equal nextIndex (.successor state))) :=
    cantorIndexTerm_successor_at_boundary_under number
  have lowerIndex : Provable (.implies premise
      (.equal (natSubTerm (triangularTerm nextIndex) current)
        (natSubTerm triangle current))) := by
    simpa [triangle, natSubTerm, triangularTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm (triangularTerm (.bound 0)) current.shift)
        nextIndex (.successor state) indexUnder)
  have lowerNumber : Provable (.implies premise
      (.equal (natSubTerm triangle current)
        (natSubTerm triangle triangle))) := by
    simpa [natSubTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm triangle.shift (.bound 0)) current triangle
        (provable_identity premise))
  have lowerZero : Provable (.implies premise
      (.equal (natSubTerm (triangularTerm nextIndex) current) .zero)) :=
    provable_eq_trans_under
      (provable_eq_trans_under lowerIndex lowerNumber)
      (provable_weaken_under (natSubTerm_self triangle))
  have upperIndex : Provable (.implies premise
      (.equal (natSubTerm (.successor current)
          (triangularTerm (.successor nextIndex)))
        (natSubTerm (.successor current) nextTriangle))) := by
    simpa [nextTriangle, natSubTerm, triangularTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm (Term.successor current).shift
          (triangularTerm (.successor (.bound 0))))
        nextIndex (.successor state) indexUnder)
  have upperNumber : Provable (.implies premise
      (.equal (natSubTerm (.successor current) nextTriangle)
        (natSubTerm (.successor triangle) nextTriangle))) := by
    simpa [natSubTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm (.successor (.bound 0)) nextTriangle.shift)
        current triangle (provable_identity premise))
  have nextShape : Provable (.equal nextTriangle
      (.successor (.add triangle (.successor state)))) :=
    provable_eq_trans (triangularTerm_successor_add (.successor state))
      (provable_axiom (.additionSuccessor triangle (.successor state)))
  have upperShape : Provable (.equal
      (natSubTerm (.successor triangle) nextTriangle)
      (natSubTerm (.successor triangle)
        (.successor (.add triangle (.successor state))))) := by
    simpa [natSubTerm, TermArgs.fromList] using
      (provable_call_replace natSubCode [.successor triangle] [] nextShape)
  have upperZero : Provable (.implies premise
      (.equal (natSubTerm (.successor current)
        (triangularTerm (.successor nextIndex))) .zero)) :=
    provable_eq_trans_under
      (provable_eq_trans_under upperIndex upperNumber)
      (provable_weaken_under
        (provable_eq_trans upperShape
          (provable_eq_trans
            (natSubTerm_successor_successor triangle
              (.add triangle (.successor state)))
            (natSubTerm_add_zero triangle (.successor state)))))
  simpa only [cantorIntervalFormula, current, nextIndex, state, premise] using
    (provable_conjoin_intro_under lowerZero upperZero)

theorem provable_bottom_elim (formula : Formula) :
    Provable (.implies .bottom formula) :=
  provable_compose
    (provable_axiom (.weaken .bottom formula.negate))
    (provable_axiom (.doubleNegation formula))

theorem provable_conjoin_elim_right (first second : Formula) :
    Provable (.implies (Formula.conjoin first second) second) := by
  let condition := Formula.implies first second.negate
  have weak : Provable (.implies second.negate condition) :=
    provable_axiom (.weaken second.negate first)
  have double : Provable (.implies condition.negate
      second.negate.negate) :=
    provable_mp (provable_contraposition second.negate condition) weak
  simpa only [Formula.conjoin, Formula.negate, condition] using
    (provable_compose double (provable_axiom (.doubleNegation second)))

theorem provable_conjoin_elim_left (first second : Formula) :
    Provable (.implies (Formula.conjoin first second) first) := by
  let condition := Formula.implies first second.negate
  have lifted : Provable (.implies first
      (.implies .bottom second.negate)) :=
    provable_weaken_under (provable_bottom_elim second.negate)
  have noFirst : Provable (.implies first.negate condition) :=
    provable_mp
      (provable_axiom (.distribute first .bottom second.negate)) lifted
  have double : Provable (.implies condition.negate
      first.negate.negate) :=
    provable_mp (provable_contraposition first.negate condition) noFirst
  simpa only [Formula.conjoin, Formula.negate, condition] using
    (provable_compose double (provable_axiom (.doubleNegation first)))

theorem provable_eq_symm_under {premise : Formula} {first second : Term}
    (given : Provable (.implies premise (.equal first second))) :
    Provable (.implies premise (.equal second first)) := by
  let template : Formula := .equal (.bound 0) first.shift
  have substitution : Provable (.implies (.equal first second)
      (.implies (.equal first first) (.equal second first))) := by
    simpa [template, AxiomCode.formula, Formula.instantiate,
      Formula.substitute, Term.substitute,
      Term.shift_instantiate, atZero] using
      (provable_axiom (.equalitySubstitution template first second))
  exact provable_under
    (provable_weaken_under (provable_axiom (.equalityReflexive first)))
    (provable_compose given substitution)

theorem provable_add_first_under (first second third : Term)
    {premise : Formula}
    (given : Provable (.implies premise (.equal first third))) :
    Provable (.implies premise
      (.equal (.add first second) (.add third second))) := by
  simpa [Term.substitute, Term.shift_instantiate, atZero] using
    (provable_eq_context_under
      (.add (.bound 0) second.shift) first third given)

theorem provable_add_second_under (first left right : Term)
    {premise : Formula}
    (given : Provable (.implies premise (.equal left right))) :
    Provable (.implies premise
      (.equal (.add first left) (.add first right))) := by
  simpa [Term.substitute, Term.shift_instantiate, atZero] using
    (provable_eq_context_under
      (.add first.shift (.bound 0)) left right given)

theorem triangularTerm_next_of_offsets_under
    (counter state remainder leftover : Term) {premise : Formula}
    (counterShape : Provable (.implies premise
      (.equal counter (.add (triangularTerm state) remainder))))
    (stateShape : Provable (.implies premise
      (.equal state (.add remainder leftover)))) :
    Provable (.implies premise
      (.equal (triangularTerm (.successor state))
        (.add (.successor counter) leftover))) := by
  let triangleNow := triangularTerm state
  let nextNumber : Term := .successor counter
  let remainderNext : Term := .successor remainder
  have stateNext : Provable (.implies premise
      (.equal (.successor state) (.add remainderNext leftover))) :=
    provable_eq_trans_under
      (provable_compose stateShape
        (provable_eq_successor_rule state (.add remainder leftover)))
      (provable_weaken_under
        (provable_eq_symm (additionSuccessorLeft_terms remainder leftover)))
  have adjusted : Provable (.implies premise
      (.equal (.add triangleNow (.successor state))
        (.add triangleNow (.add remainderNext leftover)))) :=
    provable_add_second_under triangleNow (.successor state)
      (.add remainderNext leftover) stateNext
  have combined : Provable (.implies premise
      (.equal (.add triangleNow remainderNext) nextNumber)) :=
    provable_eq_trans_under
      (provable_weaken_under
        (provable_axiom (.additionSuccessor triangleNow remainder)))
      (provable_compose (provable_eq_symm_under counterShape)
        (provable_eq_successor_rule (.add triangleNow remainder) counter))
  have adjustedNext : Provable (.implies premise
      (.equal (.add (.add triangleNow remainderNext) leftover)
        (.add nextNumber leftover))) :=
    provable_add_first_under (.add triangleNow remainderNext) leftover
      nextNumber combined
  exact provable_eq_trans_under
    (provable_weaken_under (triangularTerm_successor_add state))
    (provable_eq_trans_under adjusted
      (provable_eq_trans_under
        (provable_weaken_under (provable_eq_symm
          (additionAssociative_terms triangleNow remainderNext leftover)))
        adjustedNext))

theorem indexDifferenceTerm_of_offsets_under
    (counter state remainder leftover : Term) {premise : Formula}
    (counterShape : Provable (.implies premise
      (.equal counter (.add (triangularTerm state) remainder))))
    (stateShape : Provable (.implies premise
      (.equal state (.add remainder leftover)))) :
    Provable (.implies premise
      (.equal (indexDifferenceTerm counter state) leftover)) := by
  let nextNumber : Term := .successor counter
  let triangleNext := triangularTerm (.successor state)
  let leftSub := natSubTerm nextNumber triangleNext
  let rightSub := natSubTerm triangleNext nextNumber
  have nextShape : Provable (.implies premise
      (.equal triangleNext (.add nextNumber leftover))) :=
    triangularTerm_next_of_offsets_under counter state remainder leftover
      counterShape stateShape
  have leftChanged : Provable (.implies premise
      (.equal leftSub
        (natSubTerm nextNumber (.add nextNumber leftover)))) := by
    simpa [leftSub, natSubTerm, TermArgs.substitute, Term.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm nextNumber.shift (.bound 0))
        triangleNext (.add nextNumber leftover) nextShape)
  have rightChanged : Provable (.implies premise
      (.equal rightSub
        (natSubTerm (.add nextNumber leftover) nextNumber))) := by
    simpa [rightSub, natSubTerm, TermArgs.substitute, Term.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm (.bound 0) nextNumber.shift)
        triangleNext (.add nextNumber leftover) nextShape)
  have leftZero : Provable (.implies premise (.equal leftSub .zero)) :=
    provable_eq_trans_under leftChanged
      (provable_weaken_under (natSubTerm_add_zero nextNumber leftover))
  have rightValue : Provable (.implies premise
      (.equal rightSub leftover)) :=
    provable_eq_trans_under rightChanged
      (provable_weaken_under (natSubTerm_add_left nextNumber leftover))
  have combined : Provable (.implies premise
      (.equal (.add leftSub rightSub) (.add .zero leftover))) :=
    provable_eq_trans_under
      (provable_add_first_under leftSub rightSub .zero leftZero)
      (provable_add_second_under .zero rightSub leftover rightValue)
  exact provable_eq_trans_under
    (provable_weaken_under (indexDifferenceTerm_terms counter state))
    (provable_eq_trans_under combined
      (provable_weaken_under (additionLeftZero_terms leftover)))

theorem cantorIntervalFormula_interior_under
    (number remainder predecessor : Term) :
    Provable (.implies
      (Formula.conjoin
        (.equal number
          (.add (triangularTerm (cantorIndexTerm number)) remainder))
        (.equal (cantorIndexTerm number)
          (.add remainder (.successor predecessor))))
      (cantorIntervalFormula (.successor number))) := by
  let state := cantorIndexTerm number
  let triangle := triangularTerm state
  let nextNumber : Term := .successor number
  let triangleNext := triangularTerm (.successor state)
  let nextIndex := cantorIndexTerm nextNumber
  let counterEquation : Formula :=
    .equal number (.add triangle remainder)
  let stateEquation : Formula :=
    .equal state (.add remainder (.successor predecessor))
  let premise := Formula.conjoin counterEquation stateEquation
  have counterShape : Provable (.implies premise counterEquation) :=
    provable_conjoin_elim_left counterEquation stateEquation
  have stateShape : Provable (.implies premise stateEquation) :=
    provable_conjoin_elim_right counterEquation stateEquation
  have differenceUnder : Provable (.implies premise
      (.equal (indexDifferenceTerm number state)
        (.successor predecessor))) :=
    indexDifferenceTerm_of_offsets_under number state remainder
      (.successor predecessor) counterShape stateShape
  have indexUnder : Provable (.implies premise
      (.equal nextIndex state)) :=
    provable_compose differenceUnder
      (cantorIndexTerm_successor_of_successor_under number predecessor)
  have nextNumberShape : Provable (.implies premise
      (.equal nextNumber (.add triangle (.successor remainder)))) :=
    provable_eq_trans_under
      (provable_compose counterShape
        (provable_eq_successor_rule number (.add triangle remainder)))
      (provable_weaken_under
        (provable_eq_symm (provable_axiom
          (.additionSuccessor triangle remainder))))
  have lowerIndex : Provable (.implies premise
      (.equal (natSubTerm (triangularTerm nextIndex) nextNumber)
        (natSubTerm triangle nextNumber))) := by
    simpa [triangle, natSubTerm, triangularTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm (triangularTerm (.bound 0)) nextNumber.shift)
        nextIndex state indexUnder)
  have lowerNumber : Provable (.implies premise
      (.equal (natSubTerm triangle nextNumber)
        (natSubTerm triangle (.add triangle (.successor remainder))))) := by
    simpa [natSubTerm, TermArgs.substitute, Term.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm triangle.shift (.bound 0))
        nextNumber (.add triangle (.successor remainder)) nextNumberShape)
  have lowerZero : Provable (.implies premise
      (.equal (natSubTerm (triangularTerm nextIndex) nextNumber) .zero)) :=
    provable_eq_trans_under
      (provable_eq_trans_under lowerIndex lowerNumber)
      (provable_weaken_under
        (natSubTerm_add_zero triangle (.successor remainder)))
  have nextShape : Provable (.implies premise
      (.equal triangleNext
        (.add nextNumber (.successor predecessor)))) :=
    triangularTerm_next_of_offsets_under number state remainder
      (.successor predecessor) counterShape stateShape
  have addedShape : Provable (.implies premise
      (.equal triangleNext
        (.successor (.add nextNumber predecessor)))) :=
    provable_eq_trans_under nextShape
      (provable_weaken_under
        (provable_axiom (.additionSuccessor nextNumber predecessor)))
  have upperIndex : Provable (.implies premise
      (.equal (natSubTerm (.successor nextNumber)
          (triangularTerm (.successor nextIndex)))
        (natSubTerm (.successor nextNumber) triangleNext))) := by
    simpa [triangleNext, natSubTerm, triangularTerm,
      TermArgs.substitute, Term.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm (Term.successor nextNumber).shift
          (triangularTerm (.successor (.bound 0))))
        nextIndex state indexUnder)
  have upperNumber : Provable (.implies premise
      (.equal (natSubTerm (.successor nextNumber) triangleNext)
        (natSubTerm (.successor nextNumber)
          (.successor (.add nextNumber predecessor))))) := by
    simpa [natSubTerm, TermArgs.substitute, Term.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm (Term.successor nextNumber).shift (.bound 0))
        triangleNext (.successor (.add nextNumber predecessor)) addedShape)
  have upperZero : Provable (.implies premise
      (.equal (natSubTerm (.successor nextNumber)
        (triangularTerm (.successor nextIndex))) .zero)) :=
    provable_eq_trans_under
      (provable_eq_trans_under upperIndex upperNumber)
      (provable_weaken_under
        (provable_eq_trans
          (natSubTerm_successor_successor nextNumber
            (.add nextNumber predecessor))
          (natSubTerm_add_zero nextNumber predecessor)))
  simpa only [cantorIntervalFormula, nextIndex, nextNumber,
    premise, state, counterEquation, stateEquation] using
    (provable_conjoin_intro_under lowerZero upperZero)

def zeroOrSuccessorBody : Formula :=
  .implies (Formula.equal (.bound 0) .zero).negate
    (Formula.exists (.equal (.bound 1) (.successor (.bound 0))))

theorem zeroOrSuccessor_base :
    Provable (zeroOrSuccessorBody.instantiate .zero) := by
  let noZero : Formula := (Formula.equal .zero .zero).negate
  let successorExists : Formula :=
    Formula.exists (.equal .zero (.successor (.bound 0)))
  have contradiction : Provable (.implies noZero
      (.implies (.equal .zero .zero) .bottom)) := by
    simpa only [noZero, Formula.negate] using
      (provable_identity noZero)
  have refuted : Provable (.implies noZero .bottom) :=
    provable_under
      (provable_weaken_under
        (provable_axiom (.equalityReflexive .zero)))
      contradiction
  simpa [zeroOrSuccessorBody, noZero, successorExists,
    Formula.instantiate, Formula.substitute, Formula.exists,
    Formula.negate, Term.substitute, Term.shift,
    underBinder, atZero] using
    (provable_compose refuted (provable_bottom_elim successorExists))

theorem zeroOrSuccessor_step :
    Provable (.implies zeroOrSuccessorBody
      (zeroOrSuccessorBody.substitute atSuccessor)) := by
  let counter : Term := .bound 0
  let witnessBody : Formula :=
    .equal (.successor (.bound 1)) (.successor (.bound 0))
  have reflexive : Provable (witnessBody.instantiate counter) := by
    simpa [witnessBody, counter, AxiomCode.formula,
      Formula.instantiate, Formula.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_axiom (.equalityReflexive (.successor counter)))
  have conditional : Provable (.implies
      (Formula.equal (.successor counter) .zero).negate
      (Formula.exists witnessBody)) :=
    provable_weaken_under
      (provable_exists_from witnessBody counter reflexive)
  have result : Provable (zeroOrSuccessorBody.substitute atSuccessor) := by
    simpa [zeroOrSuccessorBody, witnessBody, Formula.substitute,
      Formula.exists, Formula.negate, Term.substitute, Term.shift,
      underBinder, atSuccessor, counter] using conditional
  exact provable_weaken_under result

theorem zeroOrSuccessor_universal :
    Provable (.universal zeroOrSuccessorBody) :=
  provable_mp (provable_mp
    (provable_axiom (.induction zeroOrSuccessorBody))
    zeroOrSuccessor_base)
    (provable_universal zeroOrSuccessor_step)

theorem provable_nonzero_successor_exists (number : Term) :
    Provable (.implies (Formula.equal number .zero).negate
      (Formula.exists (.equal number.shift (.successor (.bound 0))))) := by
  simpa [zeroOrSuccessorBody, Formula.instantiate, Formula.substitute,
    Formula.exists, Formula.negate, Term.substitute,
    Term.shift_instantiate, underBinder, atZero] using
    (provable_universal_instantiate zeroOrSuccessorBody number
      zeroOrSuccessor_universal)

theorem provable_negate_false {formula : Formula}
    (given : Provable formula) :
    Provable (.implies formula.negate .bottom) := by
  have refutation : Provable (.implies formula.negate
      (.implies formula .bottom)) := by
    simpa only [Formula.negate] using
      (provable_identity formula.negate)
  exact provable_under (provable_weaken_under given) refutation

def zeroChoiceNonzeroBody : Formula :=
  .implies (Formula.equal (.bound 0) .zero).negate
    (.equal (zeroChoiceTerm (.bound 0) (.bound 2) (.bound 1)) (.bound 1))

theorem zeroChoiceNonzero_base :
    Provable (zeroChoiceNonzeroBody.instantiate .zero) := by
  let whenZero : Term := .bound 1
  let whenPositive : Term := .bound 0
  let result : Formula :=
    .equal (zeroChoiceTerm .zero whenZero whenPositive) whenPositive
  have refuted : Provable (.implies
      (Formula.equal .zero .zero).negate result) :=
    provable_compose
      (provable_negate_false
        (provable_axiom (.equalityReflexive .zero)))
      (provable_bottom_elim result)
  simpa [zeroChoiceNonzeroBody, result, whenZero, whenPositive,
    Formula.instantiate, Formula.substitute, Formula.negate,
    zeroChoiceTerm, Term.substitute, TermArgs.substitute,
    underBinder, atZero] using refuted

theorem zeroChoiceNonzero_step :
    Provable (.implies zeroChoiceNonzeroBody
      (zeroChoiceNonzeroBody.substitute atSuccessor)) := by
  let counter : Term := .bound 0
  let whenZero : Term := .bound 2
  let whenPositive : Term := .bound 1
  have result : Provable (zeroChoiceNonzeroBody.substitute atSuccessor) := by
    simpa [zeroChoiceNonzeroBody, counter, whenZero, whenPositive,
      Formula.substitute, Formula.negate, zeroChoiceTerm,
      Term.substitute, TermArgs.substitute, atSuccessor] using
      (provable_weaken_under
        (zeroChoiceTerm_successor counter whenZero whenPositive))
  exact provable_weaken_under result

theorem zeroChoiceNonzero_universal :
    Provable (.universal (.universal (.universal zeroChoiceNonzeroBody))) := by
  have induction : Provable (.universal zeroChoiceNonzeroBody) :=
    provable_mp (provable_mp
      (provable_axiom (.induction zeroChoiceNonzeroBody))
      zeroChoiceNonzero_base)
      (provable_universal zeroChoiceNonzero_step)
  exact provable_universal (provable_universal induction)

theorem zeroChoiceTerm_nonzero
    (condition whenZero whenPositive : Term) :
    Provable (.implies (Formula.equal condition .zero).negate
      (.equal (zeroChoiceTerm condition whenZero whenPositive)
        whenPositive)) := by
  have first := provable_universal_instantiate
    (.universal (.universal zeroChoiceNonzeroBody))
    whenZero zeroChoiceNonzero_universal
  have second := provable_universal_instantiate _ whenPositive first
  have third := provable_universal_instantiate _ condition second
  simpa [zeroChoiceNonzeroBody, Formula.instantiate,
    Formula.substitute, Formula.negate, zeroChoiceTerm,
    Term.shift_substitute, Term.shift_instantiate,
    Term.substitute, TermArgs.substitute,
    Term.shift_instantiate, underBinder, atZero] using third

theorem cantorIndexTerm_successor_of_nonzero_under (number : Term) :
    Provable (.implies
      (Formula.equal
        (indexDifferenceTerm number (cantorIndexTerm number)) .zero).negate
      (.equal (cantorIndexTerm (.successor number))
        (cantorIndexTerm number))) := by
  let state := cantorIndexTerm number
  let premise : Formula :=
    (Formula.equal (indexDifferenceTerm number state) .zero).negate
  have step : Provable (.implies premise
      (.equal (cantorIndexStepTerm number state) state)) :=
    provable_eq_trans_under
      (provable_weaken_under (cantorIndexStepTerm_terms number state))
      (zeroChoiceTerm_nonzero (indexDifferenceTerm number state)
        (indexStateSuccTerm number state) state)
  simpa only [state, premise] using
    (provable_eq_trans_under
      (provable_weaken_under (cantorIndexTerm_successor number)) step)

def cantorOffsetFormula (number remainder gap : Term) : Formula :=
  Formula.conjoin
    (.equal number
      (.add (triangularTerm (cantorIndexTerm number)) remainder))
    (.equal (cantorIndexTerm number) (.add remainder gap))

theorem provable_exists_elim_shift (body conclusion : Formula)
    (given : Provable (.implies body conclusion.shift)) :
    Provable (.implies (Formula.exists body) conclusion) := by
  have contrapositive :
      Provable (.implies conclusion.shift.negate body.negate) :=
    provable_mp (provable_contraposition body conclusion.shift) given
  have generalized :
      Provable (.universal (.implies conclusion.negate.shift body.negate)) := by
    simpa only [Formula.negate, Formula.shift, Formula.substitute] using
      (provable_universal contrapositive)
  have under : Provable (.implies conclusion.negate
      (.universal body.negate)) :=
    provable_universal_under_shift conclusion.negate body.negate generalized
  have reversed : Provable (.implies (Formula.exists body)
      conclusion.negate.negate) :=
    provable_mp
      (provable_contraposition conclusion.negate (.universal body.negate))
      under
  exact provable_compose reversed
    (provable_axiom (.doubleNegation conclusion))

theorem provable_exists_elim_shift_universal (body conclusion : Formula)
    (given : Provable (.universal (.implies body conclusion.shift))) :
    Provable (.implies (Formula.exists body) conclusion) := by
  have contrapositive : Provable (.universal
      (.implies conclusion.shift.negate body.negate)) :=
    provable_mp
      (provable_mp (provable_axiom (.universalDistribute
        (.implies body conclusion.shift)
        (.implies conclusion.shift.negate body.negate)))
        (provable_universal
          (provable_contraposition body conclusion.shift)))
      given
  have generalized : Provable (.universal
      (.implies conclusion.negate.shift body.negate)) := by
    simpa only [Formula.negate, Formula.shift, Formula.substitute] using
      contrapositive
  have under : Provable (.implies conclusion.negate
      (.universal body.negate)) :=
    provable_universal_under_shift conclusion.negate body.negate generalized
  have reversed : Provable (.implies (Formula.exists body)
      conclusion.negate.negate) :=
    provable_mp
      (provable_contraposition conclusion.negate (.universal body.negate))
      under
  exact provable_compose reversed
    (provable_axiom (.doubleNegation conclusion))

theorem cantorOffsetFormula_interior_under
    (number remainder predecessor : Term) :
    Provable (.implies
      (cantorOffsetFormula number remainder (.successor predecessor))
      (cantorOffsetFormula (.successor number)
        (.successor remainder) predecessor)) := by
  let state := cantorIndexTerm number
  let triangle := triangularTerm state
  let nextNumber : Term := .successor number
  let nextIndex := cantorIndexTerm nextNumber
  let counterEquation : Formula := .equal number (.add triangle remainder)
  let stateEquation : Formula :=
    .equal state (.add remainder (.successor predecessor))
  let premise := Formula.conjoin counterEquation stateEquation
  have counterShape : Provable (.implies premise counterEquation) :=
    provable_conjoin_elim_left counterEquation stateEquation
  have stateShape : Provable (.implies premise stateEquation) :=
    provable_conjoin_elim_right counterEquation stateEquation
  have indexUnder : Provable (.implies premise
      (.equal nextIndex state)) :=
    provable_compose
      (indexDifferenceTerm_of_offsets_under number state remainder
        (.successor predecessor) counterShape stateShape)
      (cantorIndexTerm_successor_of_successor_under number predecessor)
  have nextNumberShape : Provable (.implies premise
      (.equal nextNumber (.add triangle (.successor remainder)))) :=
    provable_eq_trans_under
      (provable_compose counterShape
        (provable_eq_successor_rule number (.add triangle remainder)))
      (provable_weaken_under (provable_eq_symm
        (provable_axiom (.additionSuccessor triangle remainder))))
  have indexTriangle : Provable (.implies premise
      (.equal (triangularTerm nextIndex) triangle)) := by
    simpa [triangle, triangularTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (triangularTerm (.bound 0)) nextIndex state indexUnder)
  have replacedTriangle : Provable (.implies premise
      (.equal (.add (triangularTerm nextIndex) (.successor remainder))
        (.add triangle (.successor remainder)))) :=
    provable_add_first_under (triangularTerm nextIndex)
      (.successor remainder) triangle indexTriangle
  have newCounter : Provable (.implies premise
      (.equal nextNumber
        (.add (triangularTerm nextIndex) (.successor remainder)))) :=
    provable_eq_trans_under nextNumberShape
      (provable_eq_symm_under replacedTriangle)
  have successorShape : Provable (.equal
      (.add remainder (.successor predecessor))
      (.add (.successor remainder) predecessor)) :=
    provable_eq_trans
      (provable_axiom (.additionSuccessor remainder predecessor))
      (provable_eq_symm
        (additionSuccessorLeft_terms remainder predecessor))
  have newState : Provable (.implies premise
      (.equal nextIndex (.add (.successor remainder) predecessor))) :=
    provable_eq_trans_under indexUnder
      (provable_eq_trans_under stateShape
        (provable_weaken_under successorShape))
  simpa only [cantorOffsetFormula, premise, counterEquation,
    stateEquation, state, triangle, nextNumber, nextIndex] using
    (provable_conjoin_intro_under newCounter newState)

theorem cantorOffsetFormula_boundary_under
    (number remainder : Term) :
    Provable (.implies (cantorOffsetFormula number remainder .zero)
      (cantorOffsetFormula (.successor number) .zero
        (.successor (cantorIndexTerm number)))) := by
  let state := cantorIndexTerm number
  let triangle := triangularTerm state
  let nextNumber : Term := .successor number
  let nextIndex := cantorIndexTerm nextNumber
  let nextTriangle := triangularTerm (.successor state)
  let counterEquation : Formula := .equal number (.add triangle remainder)
  let stateEquation : Formula := .equal state (.add remainder .zero)
  let premise := Formula.conjoin counterEquation stateEquation
  have counterShape : Provable (.implies premise counterEquation) :=
    provable_conjoin_elim_left counterEquation stateEquation
  have stateShape : Provable (.implies premise stateEquation) :=
    provable_conjoin_elim_right counterEquation stateEquation
  have stateAsRemainder : Provable (.implies premise
      (.equal state remainder)) :=
    provable_eq_trans_under stateShape
      (provable_weaken_under (provable_axiom (.additionZero remainder)))
  have replacedRemainder : Provable (.implies premise
      (.equal (.add triangle remainder) (.add triangle state))) :=
    provable_add_second_under triangle remainder state
      (provable_eq_symm_under stateAsRemainder)
  have nextNumberShape : Provable (.implies premise
      (.equal nextNumber (.successor (.add triangle state)))) :=
    provable_compose
      (provable_eq_trans_under counterShape replacedRemainder)
      (provable_eq_successor_rule number (.add triangle state))
  have nextTriangleShape : Provable (.equal
      (.successor (.add triangle state)) nextTriangle) :=
    provable_eq_trans
      (provable_eq_symm (provable_axiom (.additionSuccessor triangle state)))
      (provable_eq_symm (triangularTerm_successor_add state))
  have boundaryUnder : Provable (.implies premise
      (.equal nextNumber nextTriangle)) :=
    provable_eq_trans_under nextNumberShape
      (provable_weaken_under nextTriangleShape)
  have indexUnder : Provable (.implies premise
      (.equal nextIndex (.successor state))) :=
    provable_compose boundaryUnder
      (cantorIndexTerm_successor_at_boundary_under number)
  have triangleIndex : Provable (.implies premise
      (.equal nextTriangle (triangularTerm nextIndex))) := by
    simpa [nextTriangle, triangularTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_under (triangularTerm (.bound 0))
        (.successor state) nextIndex
        (provable_eq_symm_under indexUnder))
  have newCounter : Provable (.implies premise
      (.equal nextNumber (.add (triangularTerm nextIndex) .zero))) :=
    provable_eq_trans_under boundaryUnder
      (provable_eq_trans_under triangleIndex
        (provable_weaken_under
          (provable_eq_symm (provable_axiom
            (.additionZero (triangularTerm nextIndex))))))
  have newState : Provable (.implies premise
      (.equal nextIndex (.add .zero (.successor state)))) :=
    provable_eq_trans_under indexUnder
      (provable_weaken_under
        (provable_eq_symm (additionLeftZero_terms (.successor state))))
  simpa only [cantorOffsetFormula, premise, counterEquation,
    stateEquation, state, triangle, nextNumber, nextIndex] using
    (provable_conjoin_intro_under newCounter newState)

theorem cantorOffsetFormula_implies_interval
    (number remainder gap : Term) :
    Provable (.implies (cantorOffsetFormula number remainder gap)
      (cantorIntervalFormula number)) := by
  let state := cantorIndexTerm number
  let triangle := triangularTerm state
  let nextNumber : Term := .successor number
  let nextTriangle := triangularTerm (.successor state)
  let counterEquation : Formula := .equal number (.add triangle remainder)
  let stateEquation : Formula := .equal state (.add remainder gap)
  let premise := Formula.conjoin counterEquation stateEquation
  have counterShape : Provable (.implies premise counterEquation) :=
    provable_conjoin_elim_left counterEquation stateEquation
  have stateShape : Provable (.implies premise stateEquation) :=
    provable_conjoin_elim_right counterEquation stateEquation
  have lowerReplaced : Provable (.implies premise
      (.equal (natSubTerm triangle number)
        (natSubTerm triangle (.add triangle remainder)))) := by
    simpa [natSubTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm triangle.shift (.bound 0))
        number (.add triangle remainder) counterShape)
  have lowerZero : Provable (.implies premise
      (.equal (natSubTerm triangle number) .zero)) :=
    provable_eq_trans_under lowerReplaced
      (provable_weaken_under
        (natSubTerm_add_zero triangle remainder))
  have nextShape : Provable (.implies premise
      (.equal nextTriangle (.add nextNumber gap))) :=
    triangularTerm_next_of_offsets_under number state remainder gap
      counterShape stateShape
  have upperReplaced : Provable (.implies premise
      (.equal (natSubTerm nextNumber nextTriangle)
        (natSubTerm nextNumber (.add nextNumber gap)))) := by
    simpa [natSubTerm, TermArgs.substitute,
      Term.substitute, Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (natSubTerm nextNumber.shift (.bound 0))
        nextTriangle (.add nextNumber gap) nextShape)
  have upperZero : Provable (.implies premise
      (.equal (natSubTerm nextNumber nextTriangle) .zero)) :=
    provable_eq_trans_under upperReplaced
      (provable_weaken_under (natSubTerm_add_zero nextNumber gap))
  simpa only [cantorOffsetFormula, cantorIntervalFormula, premise,
    counterEquation, stateEquation, state, triangle,
    nextNumber, nextTriangle] using
    (provable_conjoin_intro_under lowerZero upperZero)

def cantorOffsetExists (number : Term) : Formula :=
  Formula.exists (Formula.exists
    (cantorOffsetFormula number.shift.shift (.bound 1) (.bound 0)))

theorem cantorOffsetExists_intro (number remainder gap : Term) :
    Provable (.implies (cantorOffsetFormula number remainder gap)
      (cantorOffsetExists number)) := by
  let inner := cantorOffsetFormula number.shift remainder.shift (.bound 0)
  have gapIntroduction : Provable (.implies
      (cantorOffsetFormula number remainder gap) (Formula.exists inner)) := by
    simpa [inner, cantorOffsetFormula, triangularTerm, cantorIndexTerm,
      Formula.instantiate,
      Formula.substitute, Formula.exists, Formula.negate, Formula.conjoin,
      Term.substitute, TermArgs.substitute, Term.shift_instantiate, atZero] using
      (provable_exists_intro inner gap)
  have remainderIntroduction : Provable (.implies (Formula.exists inner)
      (cantorOffsetExists number)) := by
    simpa [cantorOffsetExists, inner, cantorOffsetFormula,
      triangularTerm, cantorIndexTerm,
      Formula.instantiate, Formula.substitute, Formula.exists,
      Formula.negate, Formula.conjoin, Term.substitute,
      TermArgs.substitute, underBinder, atZero, Term.shift_substitute,
      Term.shift_instantiate] using
      (provable_exists_intro
        (Formula.exists
          (cantorOffsetFormula number.shift.shift (.bound 1) (.bound 0)))
        remainder)
  exact provable_compose gapIntroduction remainderIntroduction

theorem cantorOffsetFormula_base :
    Provable (cantorOffsetFormula .zero .zero .zero) := by
  let index := cantorIndexTerm .zero
  have triangleAtZero : Provable (.equal (triangularTerm index) .zero) := by
    have changed : Provable (.equal (triangularTerm index)
        (triangularTerm .zero)) := by
      simpa [triangularTerm, TermArgs.fromList] using
        (provable_call_replace triangularCode [] [] cantorIndexTerm_zero)
    exact provable_eq_trans changed triangularCode_zero
  have counter : Provable (.equal .zero
      (.add (triangularTerm index) .zero)) :=
    provable_eq_symm
      (provable_eq_trans
        (provable_axiom (.additionZero (triangularTerm index)))
        triangleAtZero)
  have state : Provable (.equal index (.add .zero .zero)) :=
    provable_eq_trans cantorIndexTerm_zero
      (provable_eq_symm (provable_axiom (.additionZero .zero)))
  simpa [cantorOffsetFormula, index] using
    (provable_conjoin_intro counter state)

theorem cantorOffsetExists_base :
    Provable ((cantorOffsetExists (.bound 0)).instantiate .zero) := by
  have base : Provable (cantorOffsetExists .zero) :=
    provable_mp (cantorOffsetExists_intro .zero .zero .zero)
      cantorOffsetFormula_base
  simpa [cantorOffsetExists, cantorOffsetFormula, triangularTerm,
    cantorIndexTerm, Formula.instantiate,
    Formula.substitute, Formula.exists, Formula.negate, Formula.conjoin,
    Term.shift, Term.substitute, TermArgs.substitute, underBinder, atZero,
    Term.shift_substitute, Term.shift_instantiate] using base

def cantorOffsetStepBody : Formula :=
  .implies (cantorOffsetFormula (.bound 2) (.bound 1) (.bound 0))
    (cantorOffsetExists (.successor (.bound 2)))

theorem cantorOffsetStep_base :
    Provable (cantorOffsetStepBody.instantiate .zero) := by
  let number : Term := .bound 1
  let remainder : Term := .bound 0
  have base : Provable (.implies
      (cantorOffsetFormula number remainder .zero)
      (cantorOffsetExists (.successor number))) :=
    provable_compose
      (cantorOffsetFormula_boundary_under number remainder)
      (cantorOffsetExists_intro (.successor number) .zero
        (.successor (cantorIndexTerm number)))
  simpa [number, remainder, cantorOffsetStepBody, cantorOffsetExists,
    cantorOffsetFormula, triangularTerm, cantorIndexTerm,
    Formula.instantiate, Formula.substitute, Formula.exists,
    Formula.negate, Formula.conjoin, Term.shift, Term.substitute,
    TermArgs.substitute, underBinder, atZero,
    Term.shift_substitute, Term.shift_instantiate] using base

theorem cantorOffsetStep_successor :
    Provable (.implies cantorOffsetStepBody
      (cantorOffsetStepBody.substitute atSuccessor)) := by
  let number : Term := .bound 2
  let remainder : Term := .bound 1
  let predecessor : Term := .bound 0
  have interior : Provable (.implies
      (cantorOffsetFormula number remainder (.successor predecessor))
      (cantorOffsetExists (.successor number))) :=
    provable_compose
      (cantorOffsetFormula_interior_under number remainder predecessor)
      (cantorOffsetExists_intro (.successor number)
        (.successor remainder) predecessor)
  have step : Provable (cantorOffsetStepBody.substitute atSuccessor) := by
    simpa [number, remainder, predecessor, cantorOffsetStepBody, cantorOffsetExists,
      cantorOffsetFormula, triangularTerm, cantorIndexTerm,
      Formula.substitute, Formula.exists, Formula.negate,
      Formula.conjoin, Term.shift, Term.substitute,
      TermArgs.substitute, underBinder, atSuccessor,
      Term.shift_substitute] using interior
  exact provable_weaken_under step

theorem cantorOffsetStep_universal :
    Provable (.universal cantorOffsetStepBody) :=
  provable_mp (provable_mp
    (provable_axiom (.induction cantorOffsetStepBody))
    cantorOffsetStep_base)
    (provable_universal cantorOffsetStep_successor)

theorem cantorOffsetExists_step :
    Provable (.implies (cantorOffsetExists (.bound 0))
      ((cantorOffsetExists (.bound 0)).substitute atSuccessor)) := by
  let number : Term := .bound 1
  let remainder : Term := .bound 0
  let body : Formula := cantorOffsetFormula number.shift remainder.shift (.bound 0)
  let conclusion := cantorOffsetExists (.successor number)
  have all : Provable (.universal (.implies body conclusion.shift)) := by
    simpa [number, remainder, body, conclusion, cantorOffsetStepBody,
      cantorOffsetExists, cantorOffsetFormula, triangularTerm,
      cantorIndexTerm, Formula.shift, Formula.substitute,
      Formula.exists, Formula.negate, Formula.conjoin, Term.shift,
      Term.substitute, TermArgs.substitute, underBinder] using
      cantorOffsetStep_universal
  have gapEliminated : Provable (.implies (Formula.exists body)
      conclusion) :=
    provable_exists_elim_shift_universal body conclusion all
  let outer := Formula.exists
    (cantorOffsetFormula (.bound 2) (.bound 1) (.bound 0))
  let next := cantorOffsetExists (.successor (.bound 0))
  have lifted : Provable (.implies outer next.shift) := by
    simpa [number, remainder, body, conclusion, outer, next,
      cantorOffsetExists, cantorOffsetFormula, triangularTerm,
      cantorIndexTerm, Formula.shift, Formula.substitute,
      Formula.exists, Formula.negate, Formula.conjoin, Term.shift,
      Term.substitute, TermArgs.substitute, underBinder] using
      gapEliminated
  have result : Provable (.implies
      (cantorOffsetExists (.bound 0)) next) :=
    provable_exists_elim_shift outer next lifted
  simpa [next, cantorOffsetExists, cantorOffsetFormula, triangularTerm,
    cantorIndexTerm, Formula.substitute, Formula.exists,
    Formula.negate, Formula.conjoin, Term.shift, Term.substitute,
    TermArgs.substitute, underBinder, atSuccessor] using result

theorem cantorOffsetExists_universal :
    Provable (.universal (cantorOffsetExists (.bound 0))) :=
  provable_mp (provable_mp
    (provable_axiom (.induction (cantorOffsetExists (.bound 0))))
    cantorOffsetExists_base)
    (provable_universal cantorOffsetExists_step)

theorem cantorOffsetExists_terms (number : Term) :
    Provable (cantorOffsetExists number) := by
  simpa [cantorOffsetExists, cantorOffsetFormula, triangularTerm,
    cantorIndexTerm, Formula.instantiate, Formula.substitute,
    Formula.exists, Formula.negate, Formula.conjoin, Term.shift,
    Term.substitute, TermArgs.substitute, underBinder, atZero] using
    (provable_universal_instantiate (cantorOffsetExists (.bound 0))
      number cantorOffsetExists_universal)

theorem cantorOffsetExists_implies_interval (number : Term) :
    Provable (.implies (cantorOffsetExists number)
      (cantorIntervalFormula number)) := by
  let body := cantorOffsetFormula number.shift.shift (.bound 1) (.bound 0)
  let afterGap := cantorIntervalFormula number.shift
  have gapImplication : Provable (.implies body afterGap.shift) := by
    simpa [body, afterGap, cantorIntervalFormula, triangularTerm,
      cantorIndexTerm, natSubTerm, Formula.shift, Formula.substitute,
      Formula.conjoin, Formula.negate, Term.shift,
      Term.substitute, TermArgs.substitute] using
      (cantorOffsetFormula_implies_interval number.shift.shift
        (.bound 1) (.bound 0))
  have gapEliminated : Provable (.implies (Formula.exists body)
      afterGap) :=
    provable_exists_elim_shift body afterGap gapImplication
  have remainderImplication : Provable (.implies (Formula.exists body)
      (cantorIntervalFormula number).shift) := by
    simpa [afterGap, cantorIntervalFormula, triangularTerm,
      cantorIndexTerm, natSubTerm, Formula.shift, Formula.substitute,
      Formula.conjoin, Formula.negate, Term.shift,
      Term.substitute, TermArgs.substitute] using gapEliminated
  exact provable_exists_elim_shift (Formula.exists body)
    (cantorIntervalFormula number) remainderImplication

theorem cantorIntervalFormula_terms (number : Term) :
    Provable (cantorIntervalFormula number) :=
  provable_mp (cantorOffsetExists_implies_interval number)
    (cantorOffsetExists_terms number)

theorem cantorIntervalBody_universal :
    Provable (.universal cantorIntervalBody) :=
  provable_universal (cantorIntervalFormula_terms (.bound 0))

theorem cantorPairTerm_zero_zero :
    Provable (.equal (cantorPairTerm .zero .zero) .zero) := by
  have sumZero : Provable (.equal (.add .zero .zero) .zero) :=
    provable_axiom (.additionZero .zero)
  have triangleZero : Provable (.equal
      (triangularTerm (.add .zero .zero)) .zero) := by
    have converted : Provable (.equal
        (triangularTerm (.add .zero .zero)) (triangularTerm .zero)) := by
      simpa [triangularTerm, TermArgs.fromList] using
        (provable_call_replace triangularCode [] [] sumZero)
    exact provable_eq_trans converted triangularCode_zero
  exact provable_eq_trans (cantorPairCode_terms .zero .zero)
    (provable_eq_trans
      (provable_axiom (.additionZero
        (triangularTerm (.add .zero .zero)))) triangleZero)

theorem cantorPairTerm_second_successor (first second : Term) :
    Provable (.equal (cantorPairTerm first (.successor second))
      (.successor (cantorPairTerm (.successor first) second))) := by
  let leftTotal : Term := .add first (.successor second)
  let rightTotal : Term := .add (.successor first) second
  have sameTotal : Provable (.equal leftTotal rightTotal) :=
    provable_eq_trans (provable_axiom (.additionSuccessor first second))
      (provable_eq_symm (additionSuccessorLeft_terms first second))
  have sameTriangle : Provable (.equal
      (triangularTerm leftTotal) (triangularTerm rightTotal)) := by
    simpa [triangularTerm, TermArgs.fromList] using
      (provable_call_replace triangularCode [] [] sameTotal)
  have sameAddition : Provable (.equal
      (.add (triangularTerm leftTotal) (.successor second))
      (.add (triangularTerm rightTotal) (.successor second))) :=
    provable_add_first (triangularTerm leftTotal) (.successor second)
      (triangularTerm rightTotal) sameTriangle
  have successorAddition : Provable (.equal
      (.add (triangularTerm rightTotal) (.successor second))
      (.successor (.add (triangularTerm rightTotal) second))) :=
    provable_axiom (.additionSuccessor (triangularTerm rightTotal) second)
  have rightShape : Provable (.equal
      (.successor (.add (triangularTerm rightTotal) second))
      (.successor (cantorPairTerm (.successor first) second))) :=
    provable_eq_successor
      (provable_eq_symm (cantorPairCode_terms (.successor first) second))
  exact provable_eq_trans
    (cantorPairCode_terms first (.successor second))
    (provable_eq_trans sameAddition
      (provable_eq_trans successorAddition rightShape))

theorem cantorPairTerm_first_successor_zero (first : Term) :
    Provable (.equal (cantorPairTerm (.successor first) .zero)
      (.successor (cantorPairTerm .zero first))) := by
  have leftSum : Provable (.equal
      (triangularTerm (.add (.successor first) .zero))
      (triangularTerm (.successor first))) := by
    simpa [triangularTerm, TermArgs.fromList] using
      (provable_call_replace triangularCode [] []
        (provable_axiom (.additionZero (.successor first))))
  have leftShape : Provable (.equal
      (cantorPairTerm (.successor first) .zero)
      (triangularTerm (.successor first))) :=
    provable_eq_trans
      (cantorPairCode_terms (.successor first) .zero)
      (provable_eq_trans
        (provable_axiom (.additionZero
          (triangularTerm (.add (.successor first) .zero))))
        leftSum)
  have rightSum : Provable (.equal
      (triangularTerm (.add .zero first)) (triangularTerm first)) := by
    simpa [triangularTerm, TermArgs.fromList] using
      (provable_call_replace triangularCode [] []
        (additionLeftZero_terms first))
  have rightShape : Provable (.equal (cantorPairTerm .zero first)
      (.add (triangularTerm first) first)) :=
    provable_eq_trans (cantorPairCode_terms .zero first)
      (provable_add_first (triangularTerm (.add .zero first)) first
        (triangularTerm first) rightSum)
  exact provable_eq_trans leftShape
    (provable_eq_trans (triangularCode_successor first)
      (provable_eq_successor (provable_eq_symm rightShape)))

theorem cantorIndexTerm_pair_second_successor_under
    {premise : Formula} (first second : Term)
    (given : Provable (.implies premise
      (.equal (cantorIndexTerm
        (cantorPairTerm (.successor first) second))
        (.add (.successor first) second)))) :
    Provable (.implies premise
      (.equal (cantorIndexTerm
        (cantorPairTerm first (.successor second)))
        (.add first (.successor second)))) := by
  let paired := cantorPairTerm (.successor first) second
  let total : Term := .add (.successor first) second
  have stepConverted : Provable (.implies premise
      (.equal (cantorIndexStepTerm paired (cantorIndexTerm paired))
        (cantorIndexStepTerm paired total))) := by
    simpa [paired, total, cantorIndexStepTerm, cantorIndexTerm,
      cantorPairTerm, TermArgs.substitute, Term.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (cantorIndexStepTerm paired.shift (.bound 0))
        (cantorIndexTerm paired) total given)
  have nextIndex : Provable (.implies premise
      (.equal (cantorIndexTerm (.successor paired)) total)) :=
    provable_eq_trans_under
      (provable_weaken_under (cantorIndexTerm_successor paired))
      (provable_eq_trans_under stepConverted
        (provable_weaken_under
          (cantorIndexStepTerm_pair_successor first second)))
  have replacedPair : Provable (.equal
      (cantorIndexTerm (cantorPairTerm first (.successor second)))
      (cantorIndexTerm (.successor paired))) := by
    simpa [paired, cantorIndexTerm, TermArgs.fromList] using
      (provable_call_replace cantorIndexCode [] []
        (cantorPairTerm_second_successor first second))
  have totalChanged : Provable (.equal total
      (.add first (.successor second))) :=
    provable_eq_trans
      (additionSuccessorLeft_terms first second)
      (provable_eq_symm (provable_axiom (.additionSuccessor first second)))
  exact provable_eq_trans_under (provable_weaken_under replacedPair)
    (provable_eq_trans_under nextIndex (provable_weaken_under totalChanged))

theorem cantorIndexTerm_pair_first_successor_zero_under
    {premise : Formula} (first : Term)
    (given : Provable (.implies premise
      (.equal (cantorIndexTerm (cantorPairTerm .zero first))
        (.add .zero first)))) :
    Provable (.implies premise
      (.equal (cantorIndexTerm
        (cantorPairTerm (.successor first) .zero))
        (.add (.successor first) .zero))) := by
  let paired := cantorPairTerm .zero first
  let total : Term := .add .zero first
  have stepConverted : Provable (.implies premise
      (.equal (cantorIndexStepTerm paired (cantorIndexTerm paired))
        (cantorIndexStepTerm paired total))) := by
    simpa [paired, total, cantorIndexStepTerm, cantorIndexTerm,
      cantorPairTerm, TermArgs.substitute, Term.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (cantorIndexStepTerm paired.shift (.bound 0))
        (cantorIndexTerm paired) total given)
  have nextIndex : Provable (.implies premise
      (.equal (cantorIndexTerm (.successor paired))
        (.successor total))) :=
    provable_eq_trans_under
      (provable_weaken_under (cantorIndexTerm_successor paired))
      (provable_eq_trans_under stepConverted
        (provable_weaken_under
          (cantorIndexStepTerm_pair_zero first)))
  have replacedPair : Provable (.equal
      (cantorIndexTerm (cantorPairTerm (.successor first) .zero))
      (cantorIndexTerm (.successor paired))) := by
    simpa [paired, cantorIndexTerm, TermArgs.fromList] using
      (provable_call_replace cantorIndexCode [] []
        (cantorPairTerm_first_successor_zero first))
  have totalChanged : Provable (.equal (.successor total)
      (.add (.successor first) .zero)) :=
    provable_eq_trans
      (provable_eq_successor (additionLeftZero_terms first))
      (provable_eq_symm
        (provable_axiom (.additionZero (.successor first))))
  exact provable_eq_trans_under (provable_weaken_under replacedPair)
    (provable_eq_trans_under nextIndex (provable_weaken_under totalChanged))

def cantorPairIndexProperty (number first second : Term) : Formula :=
  .implies (.equal (.add first second) number)
    (.equal (cantorIndexTerm (cantorPairTerm first second))
      (.add first second))

def cantorPairIndexSlice (number second : Term) : Formula :=
  .universal (cantorPairIndexProperty number.shift (.bound 0) second.shift)

def cantorPairIndexDiagonal (number : Term) : Formula :=
  .universal (cantorPairIndexSlice number.shift (.bound 0))

theorem cantorPairIndexSlice_shift (number second : Term) :
    (cantorPairIndexSlice number second).shift =
      cantorPairIndexSlice number.shift second.shift := by
  simp [cantorPairIndexSlice, cantorPairIndexProperty,
    Formula.shift, Formula.substitute, cantorIndexTerm,
    cantorPairTerm, Term.shift_substitute, Term.substitute,
    TermArgs.substitute, underBinder] <;> simp [Term.shift]

theorem cantorPairIndexSlice_step (number second : Term) :
    Provable (.implies (cantorPairIndexSlice number second)
      (cantorPairIndexSlice number (.successor second))) := by
  let premise := cantorPairIndexSlice number second
  let first : Term := .bound 0
  let earlierCondition : Formula :=
    .equal (.add (.successor first) second.shift) number.shift
  let earlierIndex : Formula :=
    .equal (cantorIndexTerm
      (cantorPairTerm (.successor first) second.shift))
      (.add (.successor first) second.shift)
  let condition : Formula :=
    .equal (.add first (.successor second.shift)) number.shift
  let result : Formula :=
    .equal (cantorIndexTerm
      (cantorPairTerm first (.successor second.shift)))
      (.add first (.successor second.shift))
  let body := cantorPairIndexProperty number.shift.shift
    (.bound 0) second.shift.shift
  have shifted : premise.shift = .universal body := by
    change (cantorPairIndexSlice number second).shift =
      cantorPairIndexSlice number.shift second.shift
    exact cantorPairIndexSlice_shift number second
  have earlier : Provable (.implies premise.shift
      (.implies earlierCondition earlierIndex)) := by
    rw [shifted]
    simpa [first, earlierCondition, earlierIndex,
      cantorPairIndexProperty, body, AxiomCode.formula,
      Formula.instantiate,
      Formula.substitute, cantorIndexTerm, cantorPairTerm,
      Term.substitute, TermArgs.substitute, Term.shift_instantiate,
      atZero] using
      (provable_axiom (.universalEliminate body (.successor first)))
  have sumEqual : Provable (.equal
      (.add first (.successor second.shift))
      (.add (.successor first) second.shift)) :=
    provable_eq_trans (provable_axiom
      (.additionSuccessor first second.shift))
      (provable_eq_symm (additionSuccessorLeft_terms first second.shift))
  have conditionConverted : Provable (.implies condition
      earlierCondition) :=
    provable_eq_trans_under (provable_weaken_under
      (provable_eq_symm sumEqual)) (provable_identity condition)
  have indexConverted : Provable (.implies earlierIndex result) :=
    cantorIndexTerm_pair_second_successor_under first second.shift
      (provable_identity earlierIndex)
  have toEarlier : Provable (.implies
      (.implies earlierCondition earlierIndex)
      (.implies condition earlierIndex)) :=
    provable_precompose earlierIndex conditionConverted
  have toResult : Provable (.implies
      (.implies condition earlierIndex)
      (.implies condition result)) :=
    provable_mp (provable_axiom
      (.distribute condition earlierIndex result))
      (provable_weaken_under indexConverted)
  have nextBody : Provable (.implies premise.shift
      (.implies condition result)) :=
    provable_compose (provable_compose earlier toEarlier) toResult
  have nextSlice : Provable (.implies premise
      (.universal (.implies condition result))) :=
    provable_universal_under_shift premise (.implies condition result)
      (provable_universal nextBody)
  simpa [premise, cantorPairIndexSlice, cantorPairIndexProperty,
    Formula.substitute, Term.shift, Term.substitute,
    TermArgs.substitute, first, condition, result] using nextSlice

theorem cantorPairIndexSlice_substitute (number second : Term)
    (replacement : Nat → Term) :
    (cantorPairIndexSlice number second).substitute replacement =
      cantorPairIndexSlice (number.substitute replacement)
        (second.substitute replacement) := by
  simp [cantorPairIndexSlice, cantorPairIndexProperty,
    Formula.substitute, cantorIndexTerm, cantorPairTerm,
    Term.substitute, TermArgs.substitute, Term.shift_substitute,
    underBinder]

theorem Term.shift_successor (term : Term) :
    term.shift.substitute atSuccessor = term.shift := by
  simp only [Term.shift, Term.substitute_twice]
  rfl

theorem cantorPairIndexDiagonal_of_slice_zero (number : Term)
    (base : Provable (cantorPairIndexSlice number .zero)) :
    Provable (cantorPairIndexDiagonal number) := by
  let body := cantorPairIndexSlice number.shift (.bound 0)
  have initial : Provable (body.instantiate .zero) := by
    simpa only [body, Formula.instantiate,
      cantorPairIndexSlice_substitute, Term.shift_instantiate,
      Term.substitute, atZero] using base
  have advancement : Provable (.implies body
      (body.substitute atSuccessor)) := by
    simpa only [body, cantorPairIndexSlice_substitute,
      Term.shift_successor, Term.substitute, atSuccessor] using
      (cantorPairIndexSlice_step number.shift (.bound 0))
  exact provable_mp (provable_mp
    (provable_axiom (.induction body)) initial)
    (provable_universal advancement)

theorem cantorPairIndexSlice_zero_zero :
    Provable (cantorPairIndexSlice .zero .zero) := by
  let first : Term := .bound 0
  let condition : Formula := .equal (.add first .zero) .zero
  let result : Formula := .equal
    (cantorIndexTerm (cantorPairTerm first .zero)) (.add first .zero)
  have firstZero : Provable (.implies condition (.equal first .zero)) :=
    provable_eq_trans_under
      (provable_weaken_under (provable_eq_symm
        (provable_axiom (.additionZero first))))
      (provable_identity condition)
  have pairZero : Provable (.implies condition
      (.equal (cantorIndexTerm (cantorPairTerm first .zero))
        (cantorIndexTerm (cantorPairTerm .zero .zero)))) := by
    simpa [cantorIndexTerm, cantorPairTerm,
      Term.substitute, TermArgs.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under
        (cantorIndexTerm (cantorPairTerm (.bound 0) .zero))
        first .zero firstZero)
  have indexZero : Provable (.equal
      (cantorIndexTerm (cantorPairTerm .zero .zero)) .zero) := by
    have changed : Provable (.equal
        (cantorIndexTerm (cantorPairTerm .zero .zero))
        (cantorIndexTerm .zero)) := by
      simpa [cantorIndexTerm, TermArgs.fromList] using
        (provable_call_replace cantorIndexCode [] []
          cantorPairTerm_zero_zero)
    exact provable_eq_trans changed cantorIndexTerm_zero
  have answer : Provable (.implies condition result) :=
    provable_eq_trans_under
      (provable_eq_trans_under pairZero (provable_weaken_under indexZero))
      (provable_eq_symm_under (provable_identity condition))
  simpa [cantorPairIndexSlice, cantorPairIndexProperty, first,
    condition, result, Term.shift, Term.substitute] using
    (provable_universal answer)

theorem cantorPairIndexDiagonal_zero :
    Provable ((cantorPairIndexDiagonal (.bound 0)).instantiate .zero) := by
  have base : Provable (cantorPairIndexDiagonal .zero) :=
    cantorPairIndexDiagonal_of_slice_zero .zero
      cantorPairIndexSlice_zero_zero
  simpa [cantorPairIndexDiagonal, cantorPairIndexSlice,
    cantorPairIndexProperty, cantorIndexTerm, cantorPairTerm,
    Formula.instantiate,
    Formula.substitute, Term.shift, Term.substitute,
    TermArgs.substitute, underBinder, atZero] using base

theorem cantorPairIndexProperty_substitute (number first second : Term)
    (replacement : Nat → Term) :
    (cantorPairIndexProperty number first second).substitute replacement =
      cantorPairIndexProperty (number.substitute replacement)
        (first.substitute replacement) (second.substitute replacement) := by
  simp [cantorPairIndexProperty, Formula.substitute,
    cantorIndexTerm, cantorPairTerm, Term.substitute,
    TermArgs.substitute]

theorem cantorPairIndexDiagonal_substitute (number : Term)
    (replacement : Nat → Term) :
    (cantorPairIndexDiagonal number).substitute replacement =
      cantorPairIndexDiagonal (number.substitute replacement) := by
  simp [cantorPairIndexDiagonal, Formula.substitute,
    cantorPairIndexSlice_substitute, Term.shift_substitute,
    underBinder] <;> rfl

theorem cantorPairIndexDiagonal_use (number first second : Term) :
    Provable (.implies (cantorPairIndexDiagonal number)
      (cantorPairIndexProperty number first second)) := by
  have firstStep : Provable (.implies
      (cantorPairIndexDiagonal number)
      (cantorPairIndexSlice number second)) := by
    simpa only [cantorPairIndexDiagonal, AxiomCode.formula,
      Formula.instantiate,
      cantorPairIndexSlice_substitute, Term.shift_instantiate,
      Term.substitute, atZero] using
      (provable_axiom (.universalEliminate
        (cantorPairIndexSlice number.shift (.bound 0)) second))
  have secondStep : Provable (.implies
      (cantorPairIndexSlice number second)
      (cantorPairIndexProperty number first second)) := by
    simpa only [cantorPairIndexSlice, AxiomCode.formula,
      Formula.instantiate,
      cantorPairIndexProperty_substitute, Term.shift_instantiate,
      Term.substitute, atZero] using
      (provable_axiom (.universalEliminate
        (cantorPairIndexProperty number.shift (.bound 0) second.shift)
        first))
  exact provable_compose firstStep secondStep

theorem cantorPairIndexSlice_next_zero (number : Term) :
    Provable (.implies (cantorPairIndexDiagonal number)
      (cantorPairIndexSlice (.successor number) .zero)) := by
  let diagonal := cantorPairIndexDiagonal number.shift
  let first : Term := .bound 0
  let condition : Formula :=
    .equal (.add first .zero) (.successor number.shift)
  let result : Formula :=
    .equal (cantorIndexTerm (cantorPairTerm first .zero))
      (.add first .zero)
  let edge : Formula :=
    .equal (cantorIndexTerm
      (cantorPairTerm (.successor number.shift) .zero))
      (.add (.successor number.shift) .zero)
  have previous : Provable (.implies diagonal
      (cantorPairIndexProperty number.shift .zero number.shift)) :=
    cantorPairIndexDiagonal_use number.shift .zero number.shift
  have rightEdge : Provable (.implies diagonal
      (.equal (cantorIndexTerm (cantorPairTerm .zero number.shift))
        (.add .zero number.shift))) :=
    provable_under
      (provable_weaken_under (additionLeftZero_terms number.shift))
      previous
  have boundary : Provable (.implies diagonal edge) :=
    cantorIndexTerm_pair_first_successor_zero_under number.shift
      rightEdge
  have firstChanged : Provable (.implies condition
      (.equal first (.successor number.shift))) :=
    provable_eq_trans_under
      (provable_weaken_under (provable_eq_symm
        (provable_axiom (.additionZero first))))
      (provable_identity condition)
  let template : Formula :=
    .equal (cantorIndexTerm (cantorPairTerm (.bound 0) .zero))
      (.add (.bound 0) .zero)
  have substitution : Provable (.implies
      (.equal (.successor number.shift) first)
      (.implies edge result)) := by
    simpa [template, edge, result, first, AxiomCode.formula,
      Formula.instantiate, Formula.substitute,
      cantorIndexTerm, cantorPairTerm, Term.substitute,
      TermArgs.substitute, Term.shift_instantiate, atZero] using
      (provable_axiom (.equalitySubstitution template
        (.successor number.shift) first))
  have resultUnder : Provable (.implies diagonal
      (.implies condition result)) :=
    provable_compose boundary
      (provable_swap (provable_compose
        (provable_eq_symm_under firstChanged) substitution))
  have lifted : Provable (.implies (cantorPairIndexDiagonal number)
      (.universal (.implies condition result))) := by
    apply provable_universal_under_shift
    have shifted : (cantorPairIndexDiagonal number).shift = diagonal := by
      change (cantorPairIndexDiagonal number).substitute
        (fun index => .bound (index + 1)) =
        cantorPairIndexDiagonal number.shift
      rw [cantorPairIndexDiagonal_substitute]
      rfl
    simpa only [shifted] using (provable_universal resultUnder)
  simpa [cantorPairIndexSlice, cantorPairIndexProperty,
    condition, result, first, Term.shift, Term.substitute] using lifted

theorem cantorPairIndexDiagonal_from_slice_zero (number : Term) :
    Provable (.implies (cantorPairIndexSlice number .zero)
      (cantorPairIndexDiagonal number)) := by
  let body := cantorPairIndexSlice number.shift (.bound 0)
  have advancement : Provable (.implies body
      (body.substitute atSuccessor)) := by
    simpa only [body, cantorPairIndexSlice_substitute,
      Term.shift_successor, Term.substitute, atSuccessor] using
      (cantorPairIndexSlice_step number.shift (.bound 0))
  have fromBase : Provable (.implies (body.instantiate .zero)
      (.universal body)) :=
    provable_mp (provable_swap (provable_axiom (.induction body)))
      (provable_universal advancement)
  simpa only [body, Formula.instantiate,
    cantorPairIndexSlice_substitute, Term.shift_instantiate,
    Term.substitute, atZero, cantorPairIndexDiagonal] using fromBase

theorem cantorPairIndexDiagonal_step :
    Provable (.implies (cantorPairIndexDiagonal (.bound 0))
      ((cantorPairIndexDiagonal (.bound 0)).substitute atSuccessor)) := by
  have next : Provable (.implies (cantorPairIndexDiagonal (.bound 0))
      (cantorPairIndexDiagonal (.successor (.bound 0)))) :=
    provable_compose (cantorPairIndexSlice_next_zero (.bound 0))
      (cantorPairIndexDiagonal_from_slice_zero
        (.successor (.bound 0)))
  simpa only [cantorPairIndexDiagonal_substitute,
    Term.substitute, atSuccessor] using next

theorem cantorPairIndexDiagonal_universal :
    Provable (.universal (cantorPairIndexDiagonal (.bound 0))) :=
  provable_mp (provable_mp
    (provable_axiom (.induction (cantorPairIndexDiagonal (.bound 0))))
    cantorPairIndexDiagonal_zero)
    (provable_universal cantorPairIndexDiagonal_step)

theorem cantorPairIndexDiagonal_terms (number : Term) :
    Provable (cantorPairIndexDiagonal number) := by
  simpa only [Formula.instantiate, cantorPairIndexDiagonal_substitute,
    Term.substitute, atZero] using
    (provable_universal_instantiate
      (cantorPairIndexDiagonal (.bound 0)) number
      cantorPairIndexDiagonal_universal)

theorem cantorIndexTerm_pair_terms (first second : Term) :
    Provable (.equal (cantorIndexTerm (cantorPairTerm first second))
      (.add first second)) := by
  let total : Term := .add first second
  have applied : Provable (cantorPairIndexProperty total first second) :=
    provable_mp (cantorPairIndexDiagonal_use total first second)
      (cantorPairIndexDiagonal_terms total)
  exact provable_mp applied
    (provable_axiom (.equalityReflexive total))

theorem cantorLeftTerm_pair_terms (first second : Term) :
    Provable (.equal (cantorLeftTerm (cantorPairTerm first second))
      first) :=
  cantorLeftTerm_pair_of_index first second
    (cantorIndexTerm_pair_terms first second)

theorem cantorRightTerm_pair_terms (first second : Term) :
    Provable (.equal (cantorRightTerm (cantorPairTerm first second))
      second) :=
  cantorRightTerm_pair_of_index first second
    (cantorIndexTerm_pair_terms first second)

#print axioms cantorOffsetFormula_implies_interval
#print axioms cantorIndexTerm_pair_terms
#print axioms cantorLeftTerm_pair_terms
#print axioms cantorRightTerm_pair_terms
#print axioms cantorPairIndexDiagonal_universal
#print axioms cantorIntervalBody_universal
#print axioms cantorIntervalFormula_terms
#print axioms cantorOffsetExists_universal
#print axioms provable_exists_elim_shift_universal
#print axioms cantorOffsetFormula_boundary_under
#print axioms cantorOffsetFormula_interior_under
#print axioms cantorIndexTerm_successor_of_nonzero_under
#print axioms zeroChoiceTerm_nonzero
#print axioms provable_nonzero_successor_exists
#print axioms cantorIntervalFormula_interior_under
#print axioms indexDifferenceTerm_of_offsets_under
#print axioms triangularTerm_next_of_offsets_under

#print axioms provable_conjoin_elim_left
#print axioms provable_conjoin_elim_right
#print axioms provable_eq_symm_under

#print axioms indexDifferenceTerm_of_boundary_under
#print axioms cantorIndexTerm_successor_at_boundary_under
#print axioms cantorIndexTerm_successor_of_successor_under
#print axioms provable_conjoin_intro_under
#print axioms cantorIntervalFormula_at_boundary_under

#print axioms cantorIntervalFormula_correct
#print axioms cantorIntervalBody_true
#print axioms cantorIntervalBody_base
#print axioms predecessorTerm_successor
#print axioms natSubTerm_successor
#print axioms natSubTerm_successor_successor
#print axioms natSubTerm_self
#print axioms natSubTerm_add_right
#print axioms natSubTerm_add_left
#print axioms natSubTerm_add_zero
#print axioms additionAssociative_terms
#print axioms cantorRightTerm_terms
#print axioms cantorLeftTerm_terms
#print axioms cantorLeftTerm_pair_of_index
#print axioms cantorIndexTerm_pair_numerals
#print axioms cantorLeftTerm_pair_numerals
#print axioms triangularTerm_successor_add
#print axioms cantorIndexTerm_zero
#print axioms cantorIndexTerm_successor
#print axioms indexStateSuccTerm_terms
#print axioms indexNextTriangleTerm_terms
#print axioms indexDifferenceTerm_terms
#print axioms cantorIndexTerm_successor_at_boundary
#print axioms indexDifferenceTerm_of_offsets
#print axioms indexDifferenceTerm_pair_terms
#print axioms cantorPair_candidate_interval
#print axioms cantorIndexStepTerm_pair_zero
#print axioms cantorIndexStepTerm_pair_successor
#print axioms cantorIndexStepTerm_terms
#print axioms zeroChoiceTerm_zero
#print axioms zeroChoiceTerm_successor
#print axioms cantorIndexTerm_successor_of_zero
#print axioms cantorIndexTerm_successor_of_successor

end Kafes.Aritmetik
