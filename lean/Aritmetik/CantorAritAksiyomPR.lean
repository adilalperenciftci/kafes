import Aritmetik.CantorAksiyomPR
import Aritmetik.KompaktKod

namespace Kafes.Aritmetik

def cantorZeroNotSuccessorCode (term : Nat) : Nat :=
  cantorNegationCode
    (cantorEqualCode 0 (cantorTermSuccessorCode term)) + 1

def cantorSuccessorInjectiveCode (first second : Nat) : Nat :=
  cantorImplicationCode
    (cantorEqualCode (cantorTermSuccessorCode first)
      (cantorTermSuccessorCode second))
    (cantorEqualCode first second) + 1

def cantorAdditionZeroCode (term : Nat) : Nat :=
  cantorEqualCode (cantorTermAddCode term 0) term + 1

def cantorAdditionSuccessorCode (first second : Nat) : Nat :=
  cantorEqualCode
    (cantorTermAddCode first (cantorTermSuccessorCode second))
    (cantorTermSuccessorCode (cantorTermAddCode first second)) + 1

def cantorMultiplicationZeroCode (term : Nat) : Nat :=
  cantorEqualCode (cantorTermMultiplyCode term 0) 0 + 1

def cantorMultiplicationSuccessorCode (first second : Nat) : Nat :=
  cantorEqualCode
    (cantorTermMultiplyCode first (cantorTermSuccessorCode second))
    (cantorTermAddCode (cantorTermMultiplyCode first second) first) + 1

theorem cantorZeroNotSuccessorCode_correct (term : Term) :
    cantorZeroNotSuccessorCode term.cantorCode =
      cantorConclusionCode
        (Proof.fromAxiom (.zeroNotSuccessor term)).conclusion := rfl

theorem cantorSuccessorInjectiveCode_correct (first second : Term) :
    cantorSuccessorInjectiveCode first.cantorCode second.cantorCode =
      cantorConclusionCode
        (Proof.fromAxiom (.successorInjective first second)).conclusion := rfl

theorem cantorAdditionZeroCode_correct (term : Term) :
    cantorAdditionZeroCode term.cantorCode =
      cantorConclusionCode
        (Proof.fromAxiom (.additionZero term)).conclusion := rfl

theorem cantorAdditionSuccessorCode_correct (first second : Term) :
    cantorAdditionSuccessorCode first.cantorCode second.cantorCode =
      cantorConclusionCode
        (Proof.fromAxiom (.additionSuccessor first second)).conclusion := rfl

theorem cantorMultiplicationZeroCode_correct (term : Term) :
    cantorMultiplicationZeroCode term.cantorCode =
      cantorConclusionCode
        (Proof.fromAxiom (.multiplicationZero term)).conclusion := rfl

theorem cantorMultiplicationSuccessorCode_correct (first second : Term) :
    cantorMultiplicationSuccessorCode first.cantorCode second.cantorCode =
      cantorConclusionCode
        (Proof.fromAxiom (.multiplicationSuccessor first second)).conclusion := rfl

theorem cantorZeroNotSuccessorCode_primrec :
    Primrec cantorZeroNotSuccessorCode := by
  have equality : Primrec (fun term : Nat =>
      cantorEqualCode 0 (cantorTermSuccessorCode term)) :=
    cantorEqualCode_primrec.comp (Primrec.const 0)
      cantorTermSuccessorCode_primrec
  exact (Primrec.succ.comp
    (cantorNegationCode_primrec.comp equality)).of_eq (fun _ => rfl)

theorem cantorSuccessorInjectiveCode_primrec :
    Primrec₂ cantorSuccessorInjectiveCode := by
  have first : Primrec₂ (fun first (_ : Nat) =>
      cantorTermSuccessorCode first) :=
    cantorTermSuccessorCode_primrec.comp₂ Primrec₂.left
  have second : Primrec₂ (fun (_ : Nat) second =>
      cantorTermSuccessorCode second) :=
    cantorTermSuccessorCode_primrec.comp₂ Primrec₂.right
  have antecedent : Primrec₂ (fun first second : Nat =>
      cantorEqualCode (cantorTermSuccessorCode first)
        (cantorTermSuccessorCode second)) :=
    cantorEqualCode_primrec.comp₂ first second
  exact (Primrec.succ.comp₂
    (cantorImplicationCode_primrec.comp₂ antecedent
      cantorEqualCode_primrec)).of_eq (fun _ _ => rfl)

theorem cantorAdditionZeroCode_primrec :
    Primrec cantorAdditionZeroCode := by
  have added : Primrec (fun term : Nat =>
      cantorTermAddCode term 0) :=
    cantorTermAddCode_primrec.comp Primrec.id (Primrec.const 0)
  exact (Primrec.succ.comp
    (cantorEqualCode_primrec.comp added Primrec.id)).of_eq (fun _ => rfl)

theorem cantorAdditionSuccessorCode_primrec :
    Primrec₂ cantorAdditionSuccessorCode := by
  have secondSuccessor : Primrec₂ (fun (_ : Nat) second =>
      cantorTermSuccessorCode second) :=
    cantorTermSuccessorCode_primrec.comp₂ Primrec₂.right
  have left : Primrec₂ (fun first second : Nat =>
      cantorTermAddCode first (cantorTermSuccessorCode second)) :=
    cantorTermAddCode_primrec.comp₂ Primrec₂.left secondSuccessor
  have right : Primrec₂ (fun first second : Nat =>
      cantorTermSuccessorCode (cantorTermAddCode first second)) :=
    cantorTermSuccessorCode_primrec.comp₂ cantorTermAddCode_primrec
  exact (Primrec.succ.comp₂
    (cantorEqualCode_primrec.comp₂ left right)).of_eq (fun _ _ => rfl)

theorem cantorMultiplicationZeroCode_primrec :
    Primrec cantorMultiplicationZeroCode := by
  have product : Primrec (fun term : Nat =>
      cantorTermMultiplyCode term 0) :=
    cantorTermMultiplyCode_primrec.comp Primrec.id (Primrec.const 0)
  exact (Primrec.succ.comp
    (cantorEqualCode_primrec.comp product (Primrec.const 0))).of_eq
      (fun _ => rfl)

theorem cantorMultiplicationSuccessorCode_primrec :
    Primrec₂ cantorMultiplicationSuccessorCode := by
  have secondSuccessor : Primrec₂ (fun (_ : Nat) second =>
      cantorTermSuccessorCode second) :=
    cantorTermSuccessorCode_primrec.comp₂ Primrec₂.right
  have left : Primrec₂ (fun first second : Nat =>
      cantorTermMultiplyCode first (cantorTermSuccessorCode second)) :=
    cantorTermMultiplyCode_primrec.comp₂ Primrec₂.left secondSuccessor
  have right : Primrec₂ (fun first second : Nat =>
      cantorTermAddCode (cantorTermMultiplyCode first second) first) :=
    cantorTermAddCode_primrec.comp₂ cantorTermMultiplyCode_primrec
      Primrec₂.left
  exact (Primrec.succ.comp₂
    (cantorEqualCode_primrec.comp₂ left right)).of_eq (fun _ _ => rfl)

#print axioms cantorZeroNotSuccessorCode_primrec
#print axioms cantorSuccessorInjectiveCode_primrec
#print axioms cantorAdditionZeroCode_primrec
#print axioms cantorAdditionSuccessorCode_primrec
#print axioms cantorMultiplicationZeroCode_primrec
#print axioms cantorMultiplicationSuccessorCode_primrec

end Kafes.Aritmetik
