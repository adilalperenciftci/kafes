import Aritmetik.CantorGecerlilik

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

theorem cantorUnaryAxiomValid_primrec (tag : Nat)
    (bodyValid : Nat → Bool) (bodyPrimitive : Primrec bodyValid) :
    Primrec (fun number => cantorTaggedValid bodyValid tag number) :=
  ((cantorTaggedValid_primrec bodyValid bodyPrimitive).comp
    (Primrec.const tag) Primrec.id).of_eq (fun _ => rfl)

theorem cantorUnaryTermAxiomValid_primrec (tag : Nat) :
    Primrec (fun number => cantorTaggedValid cantorTermValid tag number) :=
  cantorUnaryAxiomValid_primrec tag cantorTermValid cantorTermValid_primrec

theorem cantorUnaryFormulaAxiomValid_primrec (tag : Nat) :
    Primrec (fun number => cantorTaggedValid cantorFormulaValid tag number) :=
  cantorUnaryAxiomValid_primrec tag cantorFormulaValid cantorFormulaValid_primrec

theorem cantorUnaryArgumentsAxiomValid_primrec (tag : Nat) :
    Primrec (fun number => cantorTaggedValid cantorTermArgsValid tag number) :=
  cantorUnaryAxiomValid_primrec tag cantorTermArgsValid cantorTermArgsValid_primrec

private theorem cantorUnaryTermAxiomValid_body (tag : Nat) (body : Tree) :
    cantorTaggedValid cantorTermValid tag
      (cantorTreeCode (.node (.leaf tag) body)) =
      (Term.ofTree body).isSome := by
  simpa using cantorTaggedValid_correct cantorTermValid
    (fun tree => (Term.ofTree tree).isSome)
    (fun tree => by simpa only [cantorTreeOf_code] using
      cantorTermValid_correct (cantorTreeCode tree))
    tag (.node (.leaf tag) body)

private theorem cantorUnaryFormulaAxiomValid_body (tag : Nat) (body : Tree) :
    cantorTaggedValid cantorFormulaValid tag
      (cantorTreeCode (.node (.leaf tag) body)) =
      (Formula.ofTree body).isSome := by
  simpa using cantorTaggedValid_correct cantorFormulaValid
    (fun tree => (Formula.ofTree tree).isSome)
    (fun tree => by simpa only [cantorTreeOf_code] using
      cantorFormulaValid_correct (cantorTreeCode tree))
    tag (.node (.leaf tag) body)

private theorem cantorUnaryArgumentsAxiomValid_body (tag : Nat) (body : Tree) :
    cantorTaggedValid cantorTermArgsValid tag
      (cantorTreeCode (.node (.leaf tag) body)) =
      (TermArgs.ofTree body).isSome := by
  simpa using cantorTaggedValid_correct cantorTermArgsValid
    (fun tree => (TermArgs.ofTree tree).isSome)
    (fun tree => by simpa only [cantorTreeOf_code] using
      cantorTermArgsValid_correct (cantorTreeCode tree))
    tag (.node (.leaf tag) body)

theorem cantorDoubleNegationAxiomValid_tag (body : Tree) :
    cantorTaggedValid cantorFormulaValid 2
      (cantorTreeCode (.node (.leaf 2) body)) =
      (AxiomCode.ofTree (.node (.leaf 2) body)).isSome := by
  rw [cantorUnaryFormulaAxiomValid_body]
  cases decoded : Formula.ofTree body <;> simp [AxiomCode.ofTree, decoded]

theorem cantorEqualityReflexiveAxiomValid_tag (body : Tree) :
    cantorTaggedValid cantorTermValid 3
      (cantorTreeCode (.node (.leaf 3) body)) =
      (AxiomCode.ofTree (.node (.leaf 3) body)).isSome := by
  rw [cantorUnaryTermAxiomValid_body]
  cases decoded : Term.ofTree body <;> simp [AxiomCode.ofTree, decoded]

theorem cantorZeroNotSuccessorAxiomValid_tag (body : Tree) :
    cantorTaggedValid cantorTermValid 6
      (cantorTreeCode (.node (.leaf 6) body)) =
      (AxiomCode.ofTree (.node (.leaf 6) body)).isSome := by
  rw [cantorUnaryTermAxiomValid_body]
  cases decoded : Term.ofTree body <;> simp [AxiomCode.ofTree, decoded]

theorem cantorAdditionZeroAxiomValid_tag (body : Tree) :
    cantorTaggedValid cantorTermValid 8
      (cantorTreeCode (.node (.leaf 8) body)) =
      (AxiomCode.ofTree (.node (.leaf 8) body)).isSome := by
  rw [cantorUnaryTermAxiomValid_body]
  cases decoded : Term.ofTree body <;> simp [AxiomCode.ofTree, decoded]

theorem cantorMultiplicationZeroAxiomValid_tag (body : Tree) :
    cantorTaggedValid cantorTermValid 10
      (cantorTreeCode (.node (.leaf 10) body)) =
      (AxiomCode.ofTree (.node (.leaf 10) body)).isSome := by
  rw [cantorUnaryTermAxiomValid_body]
  cases decoded : Term.ofTree body <;> simp [AxiomCode.ofTree, decoded]

theorem cantorPrimitiveSuccessorAxiomValid_tag (body : Tree) :
    cantorTaggedValid cantorTermArgsValid 13
      (cantorTreeCode (.node (.leaf 13) body)) =
      (AxiomCode.ofTree (.node (.leaf 13) body)).isSome := by
  rw [cantorUnaryArgumentsAxiomValid_body]
  cases decoded : TermArgs.ofTree body <;> simp [AxiomCode.ofTree, decoded]

theorem cantorInductionAxiomValid_tag (body : Tree) :
    cantorTaggedValid cantorFormulaValid 18
      (cantorTreeCode (.node (.leaf 18) body)) =
      (AxiomCode.ofTree (.node (.leaf 18) body)).isSome := by
  rw [cantorUnaryFormulaAxiomValid_body]
  cases decoded : Formula.ofTree body <;> simp [AxiomCode.ofTree, decoded]

#print axioms cantorUnaryAxiomValid_primrec
#print axioms cantorDoubleNegationAxiomValid_tag
#print axioms cantorPrimitiveSuccessorAxiomValid_tag
#print axioms cantorInductionAxiomValid_tag

end Kafes.Aritmetik
