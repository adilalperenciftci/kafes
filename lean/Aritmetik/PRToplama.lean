import Aritmetik.Esitlik

namespace Kafes.Aritmetik

def recursiveAddStep : PRCode :=
  .composition .successor (.cons (.projection 3 1) .nil) 3

def recursiveAdd : PRCode :=
  .recursion (.projection 1 0) recursiveAddStep 1

def recursiveAddTerm (counter parameter : Term) : Term :=
  .call recursiveAdd (.cons counter (.cons parameter .nil))

def recursiveAddBody : Formula :=
  .equal (recursiveAddTerm (.bound 0) (.bound 1))
    (.add (.bound 1) (.bound 0))

#guard recursiveAdd.eval [0, 2] == 2
#guard recursiveAdd.eval [3, 2] == 5
#guard recursiveAdd.eval [2, 0] == 2

theorem recursiveAdd_wellFormed : recursiveAdd.WellFormed := by
  simp [recursiveAdd, recursiveAddStep, PRCode.WellFormed, PRArgs.WellFormed,
    PRCode.arity, PRArgs.length]

theorem recursiveAdd_eval (counter parameter : Nat) :
    recursiveAdd.eval [counter, parameter] = parameter + counter := by
  change counter.rec parameter (fun _ previous => previous + 1) =
    parameter + counter
  induction counter with
  | zero => rfl
  | succ counter hypothesis =>
      simp only [Nat.rec, Nat.add_succ, hypothesis]

theorem provable_eq_trans_under {premise : Formula} {first middle last : Term}
    (firstMiddle : Provable (.implies premise (.equal first middle)))
    (middleLast : Provable (.implies premise (.equal middle last))) :
    Provable (.implies premise (.equal first last)) :=
  provable_under firstMiddle
    (provable_compose middleLast (provable_eq_trans_rule first middle last))

theorem recursiveAdd_zero (parameter : Term) :
    Provable (.equal (recursiveAddTerm .zero parameter) (.add parameter .zero)) := by
  have recursion : Provable (.equal (recursiveAddTerm .zero parameter)
      (.call (.projection 1 0) (.cons parameter .nil))) :=
    provable_axiom (.primitiveRecursionZero (.projection 1 0) recursiveAddStep 1
      (.cons parameter .nil))
  have projection : Provable (.equal
      (.call (.projection 1 0) (.cons parameter .nil)) parameter) :=
    provable_axiom (.primitiveProjection 1 0 (.cons parameter .nil))
  have addition : Provable (.equal (.add parameter .zero) parameter) :=
    provable_axiom (.additionZero parameter)
  exact provable_eq_trans (provable_eq_trans recursion projection)
    (provable_eq_symm addition)

theorem recursiveAdd_successor (counter parameter : Term) :
    Provable (.equal (recursiveAddTerm (.successor counter) parameter)
      (.successor (recursiveAddTerm counter parameter))) := by
  let arguments : TermArgs :=
    .cons counter (.cons (recursiveAddTerm counter parameter)
      (.cons parameter .nil))
  let selected : Term := .call (.projection 3 1) arguments
  have recursion : Provable
      (.equal (recursiveAddTerm (.successor counter) parameter)
        (.call recursiveAddStep arguments)) :=
    provable_axiom (.primitiveRecursionSuccessor (.projection 1 0)
      recursiveAddStep 1 counter (.cons parameter .nil))
  have composition : Provable
      (.equal (.call recursiveAddStep arguments)
        (.call .successor (.cons selected .nil))) :=
    provable_axiom (.primitiveComposition .successor
      (.cons (.projection 3 1) .nil) 3 arguments)
  have projection : Provable
      (.equal selected (recursiveAddTerm counter parameter)) :=
    provable_axiom (.primitiveProjection 3 1 arguments)
  have successor : Provable
      (.equal (.call .successor (.cons selected .nil))
        (.successor selected)) :=
    provable_axiom (.primitiveSuccessor (.cons selected .nil))
  exact provable_eq_trans (provable_eq_trans recursion composition)
    (provable_eq_trans successor (provable_eq_successor projection))

theorem recursiveAdd_step :
    Provable (.implies recursiveAddBody
      (recursiveAddBody.substitute atSuccessor)) := by
  have recursion : Provable
      (.equal (recursiveAddTerm (.successor (.bound 0)) (.bound 1))
        (.successor (recursiveAddTerm (.bound 0) (.bound 1)))) :=
    recursiveAdd_successor (.bound 0) (.bound 1)
  have recursionUnder : Provable (.implies recursiveAddBody
      (.equal (recursiveAddTerm (.successor (.bound 0)) (.bound 1))
        (.successor (recursiveAddTerm (.bound 0) (.bound 1))))) :=
    provable_mp (provable_axiom (.weaken _ recursiveAddBody)) recursion
  have successorUnder : Provable (.implies recursiveAddBody
      (.equal (.successor (recursiveAddTerm (.bound 0) (.bound 1)))
        (.successor (.add (.bound 1) (.bound 0))))) :=
    provable_eq_successor_rule _ _
  have addition : Provable
      (.equal (.add (.bound 1) (.successor (.bound 0)))
        (.successor (.add (.bound 1) (.bound 0)))) :=
    provable_axiom (.additionSuccessor (.bound 1) (.bound 0))
  have additionUnder : Provable (.implies recursiveAddBody
      (.equal (.successor (.add (.bound 1) (.bound 0)))
        (.add (.bound 1) (.successor (.bound 0))))) :=
    provable_mp (provable_axiom (.weaken _ recursiveAddBody))
      (provable_eq_symm addition)
  have composed := provable_eq_trans_under
    (provable_eq_trans_under recursionUnder successorUnder) additionUnder
  change Provable (.implies recursiveAddBody
    (.equal (recursiveAddTerm (.successor (.bound 0)) (.bound 1))
      (.add (.bound 1) (.successor (.bound 0)))))
  exact composed

theorem recursiveAdd_universal :
    Provable (.universal (.universal recursiveAddBody)) := by
  have base : Provable (recursiveAddBody.instantiate .zero) := by
    change Provable (.equal (recursiveAddTerm .zero (.bound 0))
      (.add (.bound 0) .zero))
    exact recursiveAdd_zero (.bound 0)
  have progression : Provable (.universal (.implies recursiveAddBody
      (recursiveAddBody.substitute atSuccessor))) :=
    provable_universal recursiveAdd_step
  have result : Provable (.universal recursiveAddBody) :=
    provable_mp (provable_mp (provable_axiom (.induction recursiveAddBody)) base)
      progression
  exact provable_universal result

#print axioms recursiveAdd_eval
#print axioms recursiveAdd_universal

end Kafes.Aritmetik
