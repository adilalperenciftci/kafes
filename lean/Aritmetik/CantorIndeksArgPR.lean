import Aritmetik.CantorIlkelAksiyomPR

namespace Kafes.Aritmetik

def cantorTermArgsTailCode (arguments : Nat) : Nat :=
  if arguments = 0 then 0 else cantorRight (arguments / 2)

theorem cantorTermArgsTailCode_nil :
    cantorTermArgsTailCode (cantorEncode TermArgs.nil) = 0 := rfl

theorem cantorTermArgsTailCode_cons (head : Term) (tail : TermArgs) :
    cantorTermArgsTailCode (cantorEncode (TermArgs.cons head tail)) =
      cantorEncode tail := by
  change (if 2 * cantorPair head.cantorCode (cantorEncode tail) + 1 = 0
    then 0
    else cantorRight
      ((2 * cantorPair head.cantorCode (cantorEncode tail) + 1) / 2)) =
    cantorEncode tail
  have half :
      (2 * cantorPair head.cantorCode (cantorEncode tail) + 1) / 2 =
        cantorPair head.cantorCode (cantorEncode tail) := by omega
  simp [half, cantorRight_pair]

theorem cantorTermArgsTailCode_primrec :
    Primrec cantorTermArgsTailCode := by
  have half : Primrec (fun arguments : Nat => arguments / 2) :=
    Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  have right : Primrec (fun arguments : Nat =>
      cantorRight (arguments / 2)) := cantorRight_primrec.comp half
  have zero : PrimrecPred (fun arguments : Nat => arguments = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  exact (Primrec.ite zero (Primrec.const 0) right).of_eq (fun _ => rfl)

def cantorTermArgsSkipCode (index arguments : Nat) : Nat :=
  index.rec arguments (fun _ remaining => cantorTermArgsTailCode remaining)

private theorem cantorTermArgsSkipCode_commute (index arguments : Nat) :
    cantorTermArgsSkipCode index (cantorTermArgsTailCode arguments) =
      cantorTermArgsTailCode (cantorTermArgsSkipCode index arguments) := by
  induction index with
  | zero => rfl
  | succ index hypothesis =>
      change cantorTermArgsTailCode
          (cantorTermArgsSkipCode index (cantorTermArgsTailCode arguments)) =
        cantorTermArgsTailCode
          (cantorTermArgsTailCode (cantorTermArgsSkipCode index arguments))
      rw [hypothesis]

theorem cantorTermArgsSkipCode_succ (index arguments : Nat) :
    cantorTermArgsSkipCode (index + 1) arguments =
      cantorTermArgsSkipCode index (cantorTermArgsTailCode arguments) := by
  change cantorTermArgsTailCode (cantorTermArgsSkipCode index arguments) =
    cantorTermArgsSkipCode index (cantorTermArgsTailCode arguments)
  exact (cantorTermArgsSkipCode_commute index arguments).symm

def cantorTermArgsGetCode (index arguments : Nat) : Nat :=
  cantorTermArgsFirstCode (cantorTermArgsSkipCode index arguments)

theorem cantorTermArgsGetCode_correct (index : Nat) (arguments : TermArgs) :
    cantorTermArgsGetCode index (cantorEncode arguments) =
      (arguments.get index).cantorCode := by
  induction index generalizing arguments with
  | zero =>
      simpa [cantorTermArgsGetCode, cantorTermArgsSkipCode, TermArgs.get]
        using cantorTermArgsFirstCode_correct arguments
  | succ index hypothesis =>
      cases arguments with
      | nil =>
          have zeroSkip (number : Nat) : cantorTermArgsSkipCode number 0 = 0 := by
            induction number with
            | zero => rfl
            | succ number previous =>
                rw [cantorTermArgsSkipCode_succ, cantorTermArgsTailCode]
                exact previous
          simp [cantorTermArgsGetCode, cantorTermArgsSkipCode_succ,
            cantorTermArgsTailCode_nil, zeroSkip, cantorTermArgsFirstCode,
            TermArgs.get, TermArgs.first]
          rfl
      | cons head tail =>
          rw [cantorTermArgsGetCode, cantorTermArgsSkipCode_succ,
            cantorTermArgsTailCode_cons]
          exact hypothesis tail

theorem cantorTermArgsSkipCode_primrec :
    Primrec₂ cantorTermArgsSkipCode := by
  have step : Primrec₂ (fun (_ : Nat) (state : Nat × Nat) =>
      cantorTermArgsTailCode state.2) :=
    cantorTermArgsTailCode_primrec.comp₂
      (Primrec.snd.comp₂ Primrec₂.right)
  exact (Primrec.nat_rec Primrec.id step).swap.of_eq (fun _ _ => rfl)

theorem cantorTermArgsGetCode_primrec :
    Primrec₂ cantorTermArgsGetCode :=
  (cantorTermArgsFirstCode_primrec.comp₂
    cantorTermArgsSkipCode_primrec).of_eq (fun _ _ => rfl)

def cantorProjectionFunctionCode (arity index : Nat) : Nat :=
  cantorTermTaggedCode 1
    (cantorTermNodeCode (2 * arity) (2 * index))

def cantorPrimitiveProjectionCode (arity index arguments : Nat) : Nat :=
  cantorEqualCode
    (cantorTermCallCode
      (cantorProjectionFunctionCode arity index) arguments)
    (cantorTermArgsGetCode index arguments) + 1

theorem cantorProjectionFunctionCode_correct (arity index : Nat) :
    cantorProjectionFunctionCode arity index =
      cantorEncode (PRCode.projection arity index) := rfl

theorem cantorPrimitiveProjectionCode_correct (arity index : Nat)
    (arguments : TermArgs) :
    cantorPrimitiveProjectionCode arity index (cantorEncode arguments) =
      cantorConclusionCode
        (Proof.fromAxiom
          (.primitiveProjection arity index arguments)).conclusion := by
  unfold cantorPrimitiveProjectionCode
  rw [cantorProjectionFunctionCode_correct,
    cantorTermCallCode_correct, cantorTermArgsGetCode_correct]
  rfl

theorem cantorProjectionFunctionCode_primrec :
    Primrec₂ cantorProjectionFunctionCode := by
  have doubleArity : Primrec₂ (fun arity (_ : Nat) => 2 * arity) :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.left
  have doubleIndex : Primrec₂ (fun (_ : Nat) index => 2 * index) :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.right
  have body : Primrec₂ (fun arity index : Nat =>
      cantorTermNodeCode (2 * arity) (2 * index)) :=
    cantorTermNodeCode_primrec.comp₂ doubleArity doubleIndex
  have tag : Primrec (fun body : Nat =>
      cantorTermTaggedCode 1 body) :=
    cantorTermTaggedCode_primrec.comp (Primrec.const 1) Primrec.id
  exact (tag.comp₂ body).of_eq (fun _ _ => rfl)

theorem cantorPrimitiveProjectionCode_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      cantorPrimitiveProjectionCode input.1 input.2.1 input.2.2) := by
  have arity : Primrec (fun input : Nat × Nat × Nat => input.1) :=
    Primrec.fst
  have index : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  have arguments : Primrec (fun input : Nat × Nat × Nat => input.2.2) :=
    Primrec.snd.comp Primrec.snd
  have function : Primrec (fun input : Nat × Nat × Nat =>
      cantorProjectionFunctionCode input.1 input.2.1) :=
    cantorProjectionFunctionCode_primrec.comp arity index
  have call : Primrec (fun input : Nat × Nat × Nat =>
      cantorTermCallCode
        (cantorProjectionFunctionCode input.1 input.2.1) input.2.2) :=
    cantorTermCallCode_primrec.comp function arguments
  have selected : Primrec (fun input : Nat × Nat × Nat =>
      cantorTermArgsGetCode input.2.1 input.2.2) :=
    cantorTermArgsGetCode_primrec.comp index arguments
  exact (Primrec.succ.comp
    (cantorEqualCode_primrec.comp call selected)).of_eq (fun _ => rfl)

#print axioms cantorTermArgsTailCode_cons
#print axioms cantorTermArgsGetCode_correct
#print axioms cantorTermArgsGetCode_primrec
#print axioms cantorPrimitiveProjectionCode_correct
#print axioms cantorPrimitiveProjectionCode_primrec

end Kafes.Aritmetik
