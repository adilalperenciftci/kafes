import Aritmetik.CantorAritAksiyomPR

namespace Kafes.Aritmetik

def cantorZeroFunctionCode (arity : Nat) : Nat :=
  cantorTermTaggedCode 0 (2 * arity)

def cantorTermCallCode (function arguments : Nat) : Nat :=
  cantorTermTaggedCode 4 (cantorTermNodeCode function arguments)

def cantorTermArgsFirstCode (arguments : Nat) : Nat :=
  if arguments = 0 then 0 else cantorLeft (arguments / 2)

def cantorPrimitiveZeroCode (arity arguments : Nat) : Nat :=
  cantorEqualCode
    (cantorTermCallCode (cantorZeroFunctionCode arity) arguments) 0 + 1

def cantorPrimitiveSuccessorCode (arguments : Nat) : Nat :=
  cantorEqualCode
    (cantorTermCallCode 0 arguments)
    (cantorTermSuccessorCode (cantorTermArgsFirstCode arguments)) + 1

theorem cantorZeroFunctionCode_correct (arity : Nat) :
    cantorZeroFunctionCode arity =
      cantorEncode (PRCode.zero arity) := rfl

theorem cantorTermCallCode_correct (function : PRCode)
    (arguments : TermArgs) :
    cantorTermCallCode (cantorEncode function) (cantorEncode arguments) =
      (Term.call function arguments).cantorCode := rfl

theorem cantorTermArgsFirstCode_correct (arguments : TermArgs) :
    cantorTermArgsFirstCode (cantorEncode arguments) =
      arguments.first.cantorCode := by
  cases arguments with
  | nil => rfl
  | cons head tail =>
      change (if 2 * cantorPair head.cantorCode (cantorEncode tail) + 1 = 0
        then 0
        else cantorLeft
          ((2 * cantorPair head.cantorCode (cantorEncode tail) + 1) / 2)) =
        head.cantorCode
      have half :
          (2 * cantorPair head.cantorCode (cantorEncode tail) + 1) / 2 =
            cantorPair head.cantorCode (cantorEncode tail) := by omega
      simp [half, cantorLeft_pair]

theorem cantorPrimitiveZeroCode_correct (arity : Nat)
    (arguments : TermArgs) :
    cantorPrimitiveZeroCode arity (cantorEncode arguments) =
      cantorConclusionCode
        (Proof.fromAxiom (.primitiveZero arity arguments)).conclusion := rfl

theorem cantorPrimitiveSuccessorCode_correct (arguments : TermArgs) :
    cantorPrimitiveSuccessorCode (cantorEncode arguments) =
      cantorConclusionCode
        (Proof.fromAxiom (.primitiveSuccessor arguments)).conclusion := by
  rw [cantorPrimitiveSuccessorCode, cantorTermArgsFirstCode_correct]
  rfl

theorem cantorZeroFunctionCode_primrec :
    Primrec cantorZeroFunctionCode := by
  have doubled : Primrec (fun arity : Nat => 2 * arity) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  exact (cantorTermTaggedCode_primrec.comp
    (Primrec.const 0) doubled).of_eq (fun _ => rfl)

theorem cantorTermCallCode_primrec :
    Primrec₂ cantorTermCallCode := by
  have fixedTag : Primrec (fun body : Nat =>
      cantorTermTaggedCode 4 body) :=
    cantorTermTaggedCode_primrec.comp (Primrec.const 4) Primrec.id
  exact (fixedTag.comp₂ cantorTermNodeCode_primrec).of_eq
    (fun _ _ => rfl)

theorem cantorTermArgsFirstCode_primrec :
    Primrec cantorTermArgsFirstCode := by
  have half : Primrec (fun arguments : Nat => arguments / 2) :=
    Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  have left : Primrec (fun arguments : Nat =>
      cantorLeft (arguments / 2)) := cantorLeft_primrec.comp half
  have zero : PrimrecPred (fun arguments : Nat => arguments = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  exact (Primrec.ite zero (Primrec.const 0) left).of_eq (fun _ => rfl)

theorem cantorPrimitiveZeroCode_primrec :
    Primrec₂ cantorPrimitiveZeroCode := by
  have function : Primrec₂ (fun arity (_ : Nat) =>
      cantorZeroFunctionCode arity) :=
    cantorZeroFunctionCode_primrec.comp₂ Primrec₂.left
  have call : Primrec₂ (fun arity arguments : Nat =>
      cantorTermCallCode (cantorZeroFunctionCode arity) arguments) :=
    cantorTermCallCode_primrec.comp₂ function Primrec₂.right
  exact (Primrec.succ.comp₂
    (cantorEqualCode_primrec.comp₂ call (Primrec₂.const 0))).of_eq
      (fun _ _ => rfl)

theorem cantorPrimitiveSuccessorCode_primrec :
    Primrec cantorPrimitiveSuccessorCode := by
  have call : Primrec (fun arguments : Nat =>
      cantorTermCallCode 0 arguments) :=
    cantorTermCallCode_primrec.comp (Primrec.const 0) Primrec.id
  have first : Primrec (fun arguments : Nat =>
      cantorTermSuccessorCode (cantorTermArgsFirstCode arguments)) :=
    cantorTermSuccessorCode_primrec.comp
      cantorTermArgsFirstCode_primrec
  exact (Primrec.succ.comp
    (cantorEqualCode_primrec.comp call first)).of_eq (fun _ => rfl)

#print axioms cantorTermArgsFirstCode_correct
#print axioms cantorPrimitiveZeroCode_primrec
#print axioms cantorPrimitiveSuccessorCode_primrec

end Kafes.Aritmetik
