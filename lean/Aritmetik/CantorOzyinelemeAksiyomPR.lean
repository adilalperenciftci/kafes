import Aritmetik.CantorIndeksArgPR

namespace Kafes.Aritmetik

def cantorRecursionFunctionCode (base step arity : Nat) : Nat :=
  cantorTermTaggedCode 3
    (cantorTermNodeCode base (cantorTermNodeCode step (2 * arity)))

theorem cantorRecursionFunctionCode_correct (base step : PRCode)
    (arity : Nat) :
    cantorRecursionFunctionCode (cantorEncode base) (cantorEncode step) arity =
      cantorEncode (PRCode.recursion base step arity) := rfl

theorem cantorRecursionFunctionCode_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      cantorRecursionFunctionCode input.1 input.2.1 input.2.2) := by
  have base : Primrec (fun input : Nat × Nat × Nat => input.1) :=
    Primrec.fst
  have step : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  have arity : Primrec (fun input : Nat × Nat × Nat => input.2.2) :=
    Primrec.snd.comp Primrec.snd
  have doubled : Primrec (fun input : Nat × Nat × Nat =>
      2 * input.2.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) arity
  have suffix : Primrec (fun input : Nat × Nat × Nat =>
      cantorTermNodeCode input.2.1 (2 * input.2.2)) :=
    cantorTermNodeCode_primrec.comp step doubled
  have body : Primrec (fun input : Nat × Nat × Nat =>
      cantorTermNodeCode input.1
        (cantorTermNodeCode input.2.1 (2 * input.2.2))) :=
    cantorTermNodeCode_primrec.comp base suffix
  exact (cantorTermTaggedCode_primrec.comp
    (Primrec.const 3) body).of_eq (fun _ => rfl)

def cantorPrimitiveRecursionZeroCode
    (base step arity arguments : Nat) : Nat :=
  cantorEqualCode
    (cantorTermCallCode
      (cantorRecursionFunctionCode base step arity)
      (cantorTermNodeCode 0 arguments))
    (cantorTermCallCode base arguments) + 1

theorem cantorPrimitiveRecursionZeroCode_correct
    (base step : PRCode) (arity : Nat) (arguments : TermArgs) :
    cantorPrimitiveRecursionZeroCode
        (cantorEncode base) (cantorEncode step) arity
        (cantorEncode arguments) =
      cantorConclusionCode
        (Proof.fromAxiom
          (.primitiveRecursionZero base step arity arguments)).conclusion := rfl

#print axioms cantorRecursionFunctionCode_primrec
#print axioms cantorPrimitiveRecursionZeroCode_correct

end Kafes.Aritmetik
