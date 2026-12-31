import Aritmetik.PRToplama

namespace Kafes.Aritmetik

def predecessorCode : PRCode :=
  .recursion (.zero 0) (.projection 2 0) 0

def subtractStepCode : PRCode :=
  .composition predecessorCode (.cons (.projection 3 1) .nil) 3

def differenceCode : PRCode :=
  .recursion (.projection 1 0) subtractStepCode 1

def natSubCode : PRCode :=
  .composition differenceCode
    (.cons (.projection 2 1) (.cons (.projection 2 0) .nil)) 2

def zeroChoiceCode : PRCode :=
  .recursion (.projection 2 0) (.projection 4 3) 2

#guard predecessorCode.eval [5] == 4
#guard natSubCode.eval [7, 3] == 4
#guard natSubCode.eval [3, 7] == 0
#guard zeroChoiceCode.eval [0, 2, 3] == 2
#guard zeroChoiceCode.eval [1, 2, 3] == 3

theorem predecessorCode_eval (number : Nat) :
    predecessorCode.eval [number] = number - 1 := by
  cases number <;> rfl

theorem differenceCode_eval (counter parameter : Nat) :
    differenceCode.eval [counter, parameter] = parameter - counter := by
  change Nat.rec (motive := fun _ => Nat) parameter
    (fun _ previous => predecessorCode.eval [previous]) counter =
    parameter - counter
  induction counter with
  | zero => rfl
  | succ counter hypothesis =>
      simp only [predecessorCode_eval]
      simp only [predecessorCode_eval] at hypothesis
      rw [hypothesis]
      omega

theorem natSubCode_eval (first second : Nat) :
    natSubCode.eval [first, second] = first - second := by
  simp [natSubCode, PRCode.eval, PRArgs.eval, differenceCode_eval]

theorem zeroChoiceCode_eval (condition whenZero whenPositive : Nat) :
    zeroChoiceCode.eval [condition, whenZero, whenPositive] =
      if condition = 0 then whenZero else whenPositive := by
  cases condition <;> rfl

theorem predecessorCode_wellFormed : predecessorCode.WellFormed := by
  simp [predecessorCode, PRCode.WellFormed, PRCode.arity]

theorem natSubCode_wellFormed : natSubCode.WellFormed := by
  simp [natSubCode, differenceCode, subtractStepCode, predecessorCode,
    PRCode.WellFormed, PRArgs.WellFormed, PRCode.arity, PRArgs.length]

theorem zeroChoiceCode_wellFormed : zeroChoiceCode.WellFormed := by
  simp [zeroChoiceCode, PRCode.WellFormed, PRCode.arity]

#print axioms natSubCode_eval
#print axioms natSubCode_wellFormed
#print axioms zeroChoiceCode_eval

end Kafes.Aritmetik
