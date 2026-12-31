import Aritmetik.CantorAksiyomUcPR
import Aritmetik.CantorAksiyomIkiPR

namespace Kafes.Aritmetik

private def cantorAxiomChecks :
    List { check : Nat → Bool // Primrec check } :=
  [⟨cantorWeakenAxiomValid, cantorWeakenAxiomValid_primrec⟩,
   ⟨cantorDistributeAxiomValid, cantorDistributeAxiomValid_primrec⟩,
   ⟨fun number => cantorTaggedValid cantorFormulaValid 2 number,
     cantorUnaryFormulaAxiomValid_primrec 2⟩,
   ⟨fun number => cantorTaggedValid cantorTermValid 3 number,
     cantorUnaryTermAxiomValid_primrec 3⟩,
   ⟨cantorEqualitySubstitutionAxiomValid,
     cantorEqualitySubstitutionAxiomValid_primrec⟩,
   ⟨cantorUniversalEliminateAxiomValid,
     cantorUniversalEliminateAxiomValid_primrec⟩,
   ⟨fun number => cantorTaggedValid cantorTermValid 6 number,
     cantorUnaryTermAxiomValid_primrec 6⟩,
   ⟨cantorBinaryAxiomValid 7 cantorTermValid cantorTermValid,
     cantorBinaryAxiomValid_primrec 7 _ _
       cantorTermValid_primrec cantorTermValid_primrec⟩,
   ⟨fun number => cantorTaggedValid cantorTermValid 8 number,
     cantorUnaryTermAxiomValid_primrec 8⟩,
   ⟨cantorBinaryAxiomValid 9 cantorTermValid cantorTermValid,
     cantorBinaryAxiomValid_primrec 9 _ _
       cantorTermValid_primrec cantorTermValid_primrec⟩,
   ⟨fun number => cantorTaggedValid cantorTermValid 10 number,
     cantorUnaryTermAxiomValid_primrec 10⟩,
   ⟨cantorBinaryAxiomValid 11 cantorTermValid cantorTermValid,
     cantorBinaryAxiomValid_primrec 11 _ _
       cantorTermValid_primrec cantorTermValid_primrec⟩,
   ⟨cantorBinaryAxiomValid 12 cantorLeafShape cantorTermArgsValid,
     cantorBinaryAxiomValid_primrec 12 _ _
       cantorLeafShape_primrec cantorTermArgsValid_primrec⟩,
   ⟨fun number => cantorTaggedValid cantorTermArgsValid 13 number,
     cantorUnaryArgumentsAxiomValid_primrec 13⟩,
   ⟨cantorPrimitiveProjectionAxiomValid,
     cantorPrimitiveProjectionAxiomValid_primrec⟩,
   ⟨cantorPrimitiveCompositionAxiomValid,
     cantorPrimitiveCompositionAxiomValid_primrec⟩,
   ⟨cantorPrimitiveRecursionZeroAxiomValid,
     cantorPrimitiveRecursionZeroAxiomValid_primrec⟩,
   ⟨cantorPrimitiveRecursionSuccessorAxiomValid,
     cantorPrimitiveRecursionSuccessorAxiomValid_primrec⟩,
   ⟨fun number => cantorTaggedValid cantorFormulaValid 18 number,
     cantorUnaryFormulaAxiomValid_primrec 18⟩,
   ⟨cantorBinaryAxiomValid 19 cantorFormulaValid cantorFormulaValid,
     cantorBinaryAxiomValid_primrec 19 _ _
       cantorFormulaValid_primrec cantorFormulaValid_primrec⟩]

private def cantorAnyCheck (checks : List (Nat → Bool)) (number : Nat) : Bool :=
  match checks with
  | [] => false
  | check :: rest => check number || cantorAnyCheck rest number

private theorem cantorAnyCheck_primrec (checks : List (Nat → Bool))
    (allPrimitive : ∀ check, check ∈ checks → Primrec check) :
    Primrec (cantorAnyCheck checks) := by
  induction checks with
  | nil =>
      exact (Primrec.const false).of_eq (fun _ => rfl)
  | cons check rest inductionHypothesis =>
      have firstPrimitive : Primrec check :=
        allPrimitive check (by simp)
      have restPrimitive : Primrec (cantorAnyCheck rest) :=
        inductionHypothesis (fun candidate member =>
          allPrimitive candidate (by simp [member]))
      have eitherPrimitive : Primrec₂ (fun first second : Bool => first || second) :=
        Primrec.dom_finite _
      exact (eitherPrimitive.comp firstPrimitive restPrimitive).of_eq
        (fun _ => rfl)

def cantorAxiomValidCandidate (number : Nat) : Bool :=
  cantorAnyCheck (cantorAxiomChecks.map Subtype.val) number

theorem cantorAxiomValidCandidate_primrec : Primrec cantorAxiomValidCandidate := by
  have allPrimitive :
      ∀ check, check ∈ cantorAxiomChecks.map Subtype.val → Primrec check := by
    intro check member
    obtain ⟨candidate, _, matched⟩ := List.mem_map.mp member
    cases matched
    exact candidate.property
  exact (cantorAnyCheck_primrec _ allPrimitive).of_eq (fun _ => rfl)

private theorem cantorTaggedValid_tree (bodyValid : Nat → Bool)
    (tag : Nat) (tree : Kafes.Sayi.Tree) :
    cantorTaggedValid bodyValid tag (cantorTreeCode tree) =
      match tree with
      | .node (.leaf foundTag) body =>
          if foundTag = tag then bodyValid (cantorTreeCode body) else false
      | _ => false := by
  rw [cantorTaggedValid_correct bodyValid
    (fun body => bodyValid (cantorTreeCode body))
    (fun _ => rfl) tag tree]
  cases tree with
  | leaf _ => rfl
  | node first body =>
      cases first with
      | node _ _ => rfl
      | leaf _ => simp

theorem cantorAxiomValidCandidate_tag6 (body : Kafes.Sayi.Tree) :
    cantorAxiomValidCandidate (cantorTreeCode (.node (.leaf 6) body)) =
      (AxiomCode.ofTree (.node (.leaf 6) body)).isSome := by
  simp [cantorAxiomValidCandidate, cantorAxiomChecks, cantorAnyCheck,
    cantorWeakenAxiomValid, cantorDistributeAxiomValid,
    cantorEqualitySubstitutionAxiomValid,
    cantorUniversalEliminateAxiomValid, cantorTaggedTripleValid,
    cantorBinaryAxiomValid, cantorPrimitiveProjectionAxiomValid,
    cantorPrimitiveCompositionAxiomValid,
    cantorPrimitiveRecursionZeroAxiomValid,
    cantorPrimitiveRecursionSuccessorAxiomValid,
    cantorTaggedValid_tree]
  rw [cantorTermValid_correct, cantorTreeOf_code]
  cases decoded : Term.ofTree body <;> simp [AxiomCode.ofTree, decoded]

#print axioms cantorAxiomValidCandidate_primrec
#print axioms cantorAxiomValidCandidate_tag6

end Kafes.Aritmetik
