import Aritmetik.CantorAksiyomTekPR

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

def cantorBinaryAxiomValid (tag : Nat)
    (firstValid secondValid : Nat → Bool) (number : Nat) : Bool :=
  cantorTaggedValid (cantorNodeShape firstValid secondValid) tag number

theorem cantorBinaryAxiomValid_primrec (tag : Nat)
    (firstValid secondValid : Nat → Bool)
    (firstPrimitive : Primrec firstValid)
    (secondPrimitive : Primrec secondValid) :
    Primrec (cantorBinaryAxiomValid tag firstValid secondValid) := by
  have body : Primrec (cantorNodeShape firstValid secondValid) :=
    cantorNodeShape_primrec firstValid secondValid
      firstPrimitive secondPrimitive
  exact ((cantorTaggedValid_primrec _ body).comp
    (Primrec.const tag) Primrec.id).of_eq (fun _ => rfl)

theorem cantorBinaryAxiomValid_body (tag : Nat)
    (firstValid secondValid : Nat → Bool) (body : Tree) :
    cantorBinaryAxiomValid tag firstValid secondValid
      (cantorTreeCode (.node (.leaf tag) body)) =
      match body with
      | .leaf _ => false
      | .node first second =>
          firstValid (cantorTreeCode first) && secondValid (cantorTreeCode second) := by
  simpa [cantorBinaryAxiomValid] using
    cantorTaggedValid_correct
      (cantorNodeShape firstValid secondValid)
      (fun tree => match tree with
        | .leaf _ => false
        | .node first second =>
            firstValid (cantorTreeCode first) && secondValid (cantorTreeCode second))
      (cantorNodeShape_correct firstValid secondValid)
      tag (.node (.leaf tag) body)

theorem cantorSuccessorInjectiveAxiomValid_tag (body : Tree) :
    cantorBinaryAxiomValid 7 cantorTermValid cantorTermValid
      (cantorTreeCode (.node (.leaf 7) body)) =
      (AxiomCode.ofTree (.node (.leaf 7) body)).isSome := by
  rw [cantorBinaryAxiomValid_body]
  cases body with
  | leaf _ => simp [AxiomCode.ofTree]
  | node first second =>
      simp only [cantorTermValid_correct, cantorTreeOf_code]
      cases firstDecoded : Term.ofTree first <;>
        cases secondDecoded : Term.ofTree second <;>
        simp [AxiomCode.ofTree, firstDecoded, secondDecoded]

theorem cantorAdditionSuccessorAxiomValid_tag (body : Tree) :
    cantorBinaryAxiomValid 9 cantorTermValid cantorTermValid
      (cantorTreeCode (.node (.leaf 9) body)) =
      (AxiomCode.ofTree (.node (.leaf 9) body)).isSome := by
  rw [cantorBinaryAxiomValid_body]
  cases body with
  | leaf _ => simp [AxiomCode.ofTree]
  | node first second =>
      simp only [cantorTermValid_correct, cantorTreeOf_code]
      cases firstDecoded : Term.ofTree first <;>
        cases secondDecoded : Term.ofTree second <;>
        simp [AxiomCode.ofTree, firstDecoded, secondDecoded]

theorem cantorMultiplicationSuccessorAxiomValid_tag (body : Tree) :
    cantorBinaryAxiomValid 11 cantorTermValid cantorTermValid
      (cantorTreeCode (.node (.leaf 11) body)) =
      (AxiomCode.ofTree (.node (.leaf 11) body)).isSome := by
  rw [cantorBinaryAxiomValid_body]
  cases body with
  | leaf _ => simp [AxiomCode.ofTree]
  | node first second =>
      simp only [cantorTermValid_correct, cantorTreeOf_code]
      cases firstDecoded : Term.ofTree first <;>
        cases secondDecoded : Term.ofTree second <;>
        simp [AxiomCode.ofTree, firstDecoded, secondDecoded]

theorem cantorUniversalDistributeAxiomValid_tag (body : Tree) :
    cantorBinaryAxiomValid 19 cantorFormulaValid cantorFormulaValid
      (cantorTreeCode (.node (.leaf 19) body)) =
      (AxiomCode.ofTree (.node (.leaf 19) body)).isSome := by
  rw [cantorBinaryAxiomValid_body]
  cases body with
  | leaf _ => simp [AxiomCode.ofTree]
  | node first second =>
      simp only [cantorFormulaValid_correct, cantorTreeOf_code]
      cases firstDecoded : Formula.ofTree first <;>
        cases secondDecoded : Formula.ofTree second <;>
        simp [AxiomCode.ofTree, firstDecoded, secondDecoded]

theorem cantorPrimitiveZeroAxiomValid_tag (body : Tree) :
    cantorBinaryAxiomValid 12 cantorLeafShape cantorTermArgsValid
      (cantorTreeCode (.node (.leaf 12) body)) =
      (AxiomCode.ofTree (.node (.leaf 12) body)).isSome := by
  rw [cantorBinaryAxiomValid_body]
  cases body with
  | leaf _ => simp [AxiomCode.ofTree]
  | node arity arguments =>
      cases arity with
      | node first second =>
          simp [AxiomCode.ofTree, cantorLeafShape_correct]
      | leaf value =>
          simp only [cantorLeafShape_correct, Bool.true_and,
            cantorTermArgsValid_correct, cantorTreeOf_code]
          cases decoded : TermArgs.ofTree arguments <;>
            simp [AxiomCode.ofTree, decoded]

#print axioms cantorBinaryAxiomValid_primrec
#print axioms cantorSuccessorInjectiveAxiomValid_tag
#print axioms cantorUniversalDistributeAxiomValid_tag
#print axioms cantorPrimitiveZeroAxiomValid_tag

end Kafes.Aritmetik
