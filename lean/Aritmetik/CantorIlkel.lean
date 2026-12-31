import Aritmetik.Cantor
import Aritmetik.PRToplama

namespace Kafes.Aritmetik

def triangularStepCode : PRCode :=
  .composition .successor
    (.cons (.composition recursiveAdd
      (.cons (.projection 2 0) (.cons (.projection 2 1) .nil)) 2) .nil) 2

def triangularCode : PRCode :=
  .recursion (.zero 0) triangularStepCode 0

def cantorSumCode : PRCode :=
  .composition recursiveAdd
    (.cons (.projection 2 1) (.cons (.projection 2 0) .nil)) 2

def cantorPairCode : PRCode :=
  .composition recursiveAdd
    (.cons (.projection 2 1)
      (.cons (.composition triangularCode (.cons cantorSumCode .nil) 2)
        .nil)) 2

#guard triangularCode.eval [0] == 0
#guard triangularCode.eval [4] == 10
#guard cantorPairCode.eval [2, 3] == 18

theorem triangularStepCode_eval (index previous : Nat) :
    triangularStepCode.eval [index, previous] = previous + index + 1 := by
  simp [triangularStepCode, PRCode.eval, PRArgs.eval, recursiveAdd_eval]

theorem triangularCode_eval (number : Nat) :
    triangularCode.eval [number] = triangular number := by
  change Nat.rec (motive := fun _ => Nat) 0
      (fun index previous => triangularStepCode.eval [index, previous]) number =
    Nat.rec (motive := fun _ => Nat) 0
      (fun index previous => previous + index + 1) number
  simp only [triangularStepCode_eval]

theorem cantorSumCode_eval (first second : Nat) :
    cantorSumCode.eval [first, second] = first + second := by
  simp [cantorSumCode, PRCode.eval, PRArgs.eval, recursiveAdd_eval]

theorem cantorPairCode_eval (first second : Nat) :
    cantorPairCode.eval [first, second] = cantorPair first second := by
  simp [cantorPairCode, cantorPair, PRCode.eval, PRArgs.eval,
    cantorSumCode_eval, triangularCode_eval, recursiveAdd_eval]

theorem triangularCode_wellFormed : triangularCode.WellFormed := by
  simp [triangularCode, triangularStepCode, recursiveAdd,
    recursiveAddStep, PRCode.WellFormed, PRArgs.WellFormed,
    PRCode.arity, PRArgs.length]

theorem cantorSumCode_wellFormed : cantorSumCode.WellFormed := by
  simp [cantorSumCode, recursiveAdd, recursiveAddStep, PRCode.WellFormed,
    PRArgs.WellFormed, PRCode.arity, PRArgs.length]

theorem cantorPairCode_wellFormed : cantorPairCode.WellFormed := by
  simp [cantorPairCode, recursiveAddStep, triangularStepCode,
    cantorSumCode, recursiveAdd,
    PRCode.WellFormed, PRArgs.WellFormed, PRCode.arity, PRArgs.length,
    triangularCode]

#print axioms triangularCode_eval
#print axioms cantorPairCode_eval
#print axioms cantorPairCode_wellFormed

end Kafes.Aritmetik
