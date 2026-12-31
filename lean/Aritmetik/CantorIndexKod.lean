import Aritmetik.CantorIlkel
import Aritmetik.PRTemel

namespace Kafes.Aritmetik

def composeUnaryTwo (outer inner : PRCode) : PRCode :=
  .composition outer (.cons inner .nil) 2

def composeBinaryTwo (outer first second : PRCode) : PRCode :=
  .composition outer (.cons first (.cons second .nil)) 2

theorem composeUnaryTwo_eval (outer inner : PRCode)
    (first second : Nat) :
    (composeUnaryTwo outer inner).eval [first, second] =
      outer.eval [inner.eval [first, second]] := rfl

theorem composeBinaryTwo_eval (outer firstCode secondCode : PRCode)
    (first second : Nat) :
    (composeBinaryTwo outer firstCode secondCode).eval [first, second] =
      outer.eval [firstCode.eval [first, second],
        secondCode.eval [first, second]] := rfl

def indexCounterSuccCode : PRCode :=
  composeUnaryTwo .successor (.projection 2 0)

def indexStateSuccCode : PRCode :=
  composeUnaryTwo .successor (.projection 2 1)

def indexNextTriangleCode : PRCode :=
  composeUnaryTwo triangularCode indexStateSuccCode

def indexDifferenceCode : PRCode :=
  composeBinaryTwo cantorSumCode
    (composeBinaryTwo natSubCode indexCounterSuccCode indexNextTriangleCode)
    (composeBinaryTwo natSubCode indexNextTriangleCode indexCounterSuccCode)

def cantorIndexStepCode : PRCode :=
  .composition zeroChoiceCode
    (.cons indexDifferenceCode
      (.cons indexStateSuccCode (.cons (.projection 2 1) .nil))) 2

def cantorIndexCode : PRCode :=
  .recursion (.zero 0) cantorIndexStepCode 0

#guard cantorIndexCode.eval [0] == 0
#guard cantorIndexCode.eval [18] == 5

theorem indexCounterSuccCode_eval (counter state : Nat) :
    indexCounterSuccCode.eval [counter, state] = counter + 1 := by
  simp [indexCounterSuccCode, composeUnaryTwo_eval, PRCode.eval]

theorem indexStateSuccCode_eval (counter state : Nat) :
    indexStateSuccCode.eval [counter, state] = state + 1 := by
  simp [indexStateSuccCode, composeUnaryTwo_eval, PRCode.eval]

theorem indexNextTriangleCode_eval (counter state : Nat) :
    indexNextTriangleCode.eval [counter, state] = triangular (state + 1) := by
  rw [indexNextTriangleCode, composeUnaryTwo_eval,
    indexStateSuccCode_eval, triangularCode_eval]

theorem indexDifferenceCode_eval (counter state : Nat) :
    indexDifferenceCode.eval [counter, state] =
      (counter + 1 - triangular (state + 1)) +
        (triangular (state + 1) - (counter + 1)) := by
  simp only [indexDifferenceCode, composeBinaryTwo_eval,
    natSubCode_eval, cantorSumCode_eval,
    indexCounterSuccCode_eval, indexNextTriangleCode_eval]

theorem cantorIndexStepCode_eval (counter state : Nat) :
    cantorIndexStepCode.eval [counter, state] =
      if counter + 1 = triangular (state + 1)
      then state + 1 else state := by
  have shaped : cantorIndexStepCode.eval [counter, state] =
      zeroChoiceCode.eval
        [indexDifferenceCode.eval [counter, state],
          indexStateSuccCode.eval [counter, state], state] := rfl
  rw [shaped, zeroChoiceCode_eval, indexDifferenceCode_eval,
    indexStateSuccCode_eval]
  by_cases equal : counter + 1 = triangular (state + 1)
  · simp [equal]
  · have unequal : (counter + 1 - triangular (state + 1)) +
        (triangular (state + 1) - (counter + 1)) ≠ 0 := by omega
    simp only [ite_eq_right unequal, ite_eq_right equal]

theorem cantorIndexCode_eval (number : Nat) :
    cantorIndexCode.eval [number] = cantorIndex number := by
  change Nat.rec (motive := fun _ => Nat) 0
      (fun counter state => cantorIndexStepCode.eval [counter, state]) number =
    Nat.rec (motive := fun _ => Nat) 0
      (fun counter state =>
        if counter + 1 = triangular (state + 1)
        then state + 1 else state) number
  simp only [cantorIndexStepCode_eval]

theorem composeUnaryTwo_wellFormed (outer inner : PRCode)
    (outerWellFormed : outer.WellFormed) (outerArity : outer.arity = 1)
    (innerWellFormed : inner.WellFormed) (innerArity : inner.arity = 2) :
    (composeUnaryTwo outer inner).WellFormed := by
  simp [composeUnaryTwo, PRCode.WellFormed, PRArgs.WellFormed,
    PRArgs.length, outerWellFormed, outerArity, innerWellFormed, innerArity]

theorem composeBinaryTwo_wellFormed (outer first second : PRCode)
    (outerWellFormed : outer.WellFormed) (outerArity : outer.arity = 2)
    (firstWellFormed : first.WellFormed) (firstArity : first.arity = 2)
    (secondWellFormed : second.WellFormed) (secondArity : second.arity = 2) :
    (composeBinaryTwo outer first second).WellFormed := by
  simp [composeBinaryTwo, PRCode.WellFormed, PRArgs.WellFormed,
    PRArgs.length, outerWellFormed, outerArity, firstWellFormed, firstArity,
    secondWellFormed, secondArity]

theorem indexCounterSuccCode_wellFormed :
    indexCounterSuccCode.WellFormed := by
  apply composeUnaryTwo_wellFormed
  · trivial
  · rfl
  · change 0 < 2
    decide
  · rfl

theorem indexStateSuccCode_wellFormed :
    indexStateSuccCode.WellFormed := by
  apply composeUnaryTwo_wellFormed
  · trivial
  · rfl
  · change 1 < 2
    decide
  · rfl

theorem indexNextTriangleCode_wellFormed :
    indexNextTriangleCode.WellFormed := by
  apply composeUnaryTwo_wellFormed
  · exact triangularCode_wellFormed
  · rfl
  · exact indexStateSuccCode_wellFormed
  · rfl

theorem indexDifferenceCode_wellFormed :
    indexDifferenceCode.WellFormed := by
  apply composeBinaryTwo_wellFormed
  · exact cantorSumCode_wellFormed
  · rfl
  · apply composeBinaryTwo_wellFormed
    · exact natSubCode_wellFormed
    · rfl
    · exact indexCounterSuccCode_wellFormed
    · rfl
    · exact indexNextTriangleCode_wellFormed
    · rfl
  · rfl
  · apply composeBinaryTwo_wellFormed
    · exact natSubCode_wellFormed
    · rfl
    · exact indexNextTriangleCode_wellFormed
    · rfl
    · exact indexCounterSuccCode_wellFormed
    · rfl
  · rfl

theorem cantorIndexStepCode_wellFormed :
    cantorIndexStepCode.WellFormed := by
  change zeroChoiceCode.WellFormed ∧
    (PRArgs.cons indexDifferenceCode
      (.cons indexStateSuccCode (.cons (.projection 2 1) .nil))).length =
      zeroChoiceCode.arity ∧
    (PRArgs.cons indexDifferenceCode
      (.cons indexStateSuccCode (.cons (.projection 2 1) .nil))).WellFormed 2
  refine ⟨zeroChoiceCode_wellFormed, rfl, ?_⟩
  change indexDifferenceCode.WellFormed ∧ indexDifferenceCode.arity = 2 ∧
    indexStateSuccCode.WellFormed ∧ indexStateSuccCode.arity = 2 ∧
      (PRCode.projection 2 1).WellFormed ∧
        (PRCode.projection 2 1).arity = 2 ∧ True
  exact ⟨indexDifferenceCode_wellFormed, rfl,
    indexStateSuccCode_wellFormed, rfl, (by change 1 < 2; decide),
    rfl, trivial⟩

theorem cantorIndexCode_wellFormed : cantorIndexCode.WellFormed := by
  exact ⟨trivial, cantorIndexStepCode_wellFormed, rfl, rfl⟩

def cantorRightCode : PRCode :=
  .composition natSubCode
    (.cons (.projection 1 0)
      (.cons (.composition triangularCode (.cons cantorIndexCode .nil) 1)
        .nil)) 1

def cantorLeftCode : PRCode :=
  .composition natSubCode (.cons cantorIndexCode (.cons cantorRightCode .nil)) 1

#guard cantorRightCode.eval [18] == 3
#guard cantorLeftCode.eval [18] == 2

theorem cantorRightCode_eval (number : Nat) :
    cantorRightCode.eval [number] = cantorRight number := by
  simp [cantorRightCode, cantorRight, PRCode.eval, PRArgs.eval,
    natSubCode_eval, triangularCode_eval, cantorIndexCode_eval]

theorem cantorLeftCode_eval (number : Nat) :
    cantorLeftCode.eval [number] = cantorLeft number := by
  simp [cantorLeftCode, cantorLeft, PRCode.eval, PRArgs.eval,
    natSubCode_eval, cantorIndexCode_eval, cantorRightCode_eval]

theorem cantorRightCode_wellFormed : cantorRightCode.WellFormed := by
  have nested :
      (PRCode.composition triangularCode (.cons cantorIndexCode .nil) 1).WellFormed :=
    ⟨triangularCode_wellFormed, rfl, cantorIndexCode_wellFormed, rfl, trivial⟩
  change natSubCode.WellFormed ∧
    (PRArgs.cons (.projection 1 0)
      (.cons (.composition triangularCode (.cons cantorIndexCode .nil) 1)
        .nil)).length = natSubCode.arity ∧
    (PRArgs.cons (.projection 1 0)
      (.cons (.composition triangularCode (.cons cantorIndexCode .nil) 1)
        .nil)).WellFormed 1
  exact ⟨natSubCode_wellFormed, rfl,
    (by change 0 < 1; decide), rfl, nested, rfl, trivial⟩

theorem cantorLeftCode_wellFormed : cantorLeftCode.WellFormed := by
  exact ⟨natSubCode_wellFormed, rfl,
    cantorIndexCode_wellFormed, rfl, cantorRightCode_wellFormed, rfl, trivial⟩

#print axioms cantorIndexStepCode_eval
#print axioms cantorIndexCode_eval
#print axioms cantorIndexCode_wellFormed
#print axioms cantorRightCode_eval
#print axioms cantorLeftCode_eval
#print axioms cantorLeftCode_wellFormed

end Kafes.Aritmetik
