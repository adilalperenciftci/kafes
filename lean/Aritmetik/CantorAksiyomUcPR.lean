import Aritmetik.CantorGecerlilik

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

def cantorTaggedTripleValid (tag : Nat)
    (firstValid secondValid thirdValid : Nat → Bool) (number : Nat) : Bool :=
  cantorTaggedValid
    (cantorNodeShape firstValid (cantorNodeShape secondValid thirdValid))
    tag number

theorem cantorTaggedTripleValid_primrec (tag : Nat)
    (firstValid secondValid thirdValid : Nat → Bool)
    (firstPrimitive : Primrec firstValid)
    (secondPrimitive : Primrec secondValid)
    (thirdPrimitive : Primrec thirdValid) :
    Primrec (cantorTaggedTripleValid tag firstValid secondValid thirdValid) := by
  have last : Primrec (cantorNodeShape secondValid thirdValid) :=
    cantorNodeShape_primrec _ _ secondPrimitive thirdPrimitive
  have body : Primrec
      (cantorNodeShape firstValid (cantorNodeShape secondValid thirdValid)) :=
    cantorNodeShape_primrec _ _ firstPrimitive last
  exact ((cantorTaggedValid_primrec _ body).comp
    (Primrec.const tag) Primrec.id).of_eq (fun _ => rfl)

theorem cantorTaggedTripleValid_correct (tag : Nat)
    (firstValid secondValid thirdValid : Nat → Bool)
    (firstTreeValid secondTreeValid thirdTreeValid : Tree → Bool)
    (firstCorrect : ∀ tree, firstValid (cantorTreeCode tree) = firstTreeValid tree)
    (secondCorrect : ∀ tree, secondValid (cantorTreeCode tree) = secondTreeValid tree)
    (thirdCorrect : ∀ tree, thirdValid (cantorTreeCode tree) = thirdTreeValid tree)
    (tree : Tree) :
    cantorTaggedTripleValid tag firstValid secondValid thirdValid
      (cantorTreeCode tree) =
        match tree with
        | .node (.leaf foundTag) (.node first (.node second third)) =>
            if foundTag = tag then
              firstTreeValid first && secondTreeValid second && thirdTreeValid third
            else false
        | _ => false := by
  have bodyCorrect (body : Tree) :
      cantorNodeShape firstValid (cantorNodeShape secondValid thirdValid)
        (cantorTreeCode body) =
        match body with
        | .node first (.node second third) =>
            firstTreeValid first && secondTreeValid second && thirdTreeValid third
        | _ => false := by
    cases body with
    | leaf _ => simp [cantorNodeShape_correct]
    | node first rest =>
        cases rest with
        | leaf _ => simp [cantorNodeShape_correct]
        | node second third =>
            simp [cantorNodeShape_correct, firstCorrect,
              secondCorrect, thirdCorrect, Bool.and_assoc]
  unfold cantorTaggedTripleValid
  rw [cantorTaggedValid_correct _ _ bodyCorrect tag tree]
  cases tree with
  | leaf _ => rfl
  | node first body =>
      cases first with
      | node _ _ => rfl
      | leaf foundTag =>
          cases body with
          | leaf _ => by_cases same : foundTag = tag <;> simp [same]
          | node first rest =>
              cases rest with
              | leaf _ => by_cases same : foundTag = tag <;> simp [same]
              | node second third =>
                  by_cases same : foundTag = tag <;> simp [same]

def cantorDistributeAxiomValid (number : Nat) : Bool :=
  cantorTaggedTripleValid 1
    cantorFormulaValid cantorFormulaValid cantorFormulaValid number

theorem cantorDistributeAxiomValid_primrec :
    Primrec cantorDistributeAxiomValid := by
  exact (cantorTaggedTripleValid_primrec 1 _ _ _
    cantorFormulaValid_primrec cantorFormulaValid_primrec
    cantorFormulaValid_primrec).of_eq (fun _ => rfl)

theorem cantorDistributeAxiomValid_tag (body : Tree) :
    cantorDistributeAxiomValid
      (cantorTreeCode (.node (.leaf 1) body)) =
      (AxiomCode.ofTree (.node (.leaf 1) body)).isSome := by
  rw [cantorDistributeAxiomValid,
    cantorTaggedTripleValid_correct 1 _ _ _
      (fun tree => (Formula.ofTree tree).isSome)
      (fun tree => (Formula.ofTree tree).isSome)
      (fun tree => (Formula.ofTree tree).isSome)]
  · cases body with
    | leaf _ => simp [AxiomCode.ofTree]
    | node first rest =>
        cases rest with
        | leaf _ => simp [AxiomCode.ofTree]
        | node second third =>
            simp only [AxiomCode.ofTree]
            cases Formula.ofTree first <;>
              cases Formula.ofTree second <;>
              cases Formula.ofTree third <;> rfl
  all_goals intro tree
  all_goals simpa only [cantorTreeOf_code] using cantorFormulaValid_correct (cantorTreeCode tree)

def cantorEqualitySubstitutionAxiomValid (number : Nat) : Bool :=
  cantorTaggedTripleValid 4
    cantorFormulaValid cantorTermValid cantorTermValid number

theorem cantorEqualitySubstitutionAxiomValid_primrec :
    Primrec cantorEqualitySubstitutionAxiomValid := by
  exact (cantorTaggedTripleValid_primrec 4 _ _ _
    cantorFormulaValid_primrec cantorTermValid_primrec
    cantorTermValid_primrec).of_eq (fun _ => rfl)

theorem cantorEqualitySubstitutionAxiomValid_tag (body : Tree) :
    cantorEqualitySubstitutionAxiomValid
      (cantorTreeCode (.node (.leaf 4) body)) =
      (AxiomCode.ofTree (.node (.leaf 4) body)).isSome := by
  rw [cantorEqualitySubstitutionAxiomValid,
    cantorTaggedTripleValid_correct 4 _ _ _
      (fun tree => (Formula.ofTree tree).isSome)
      (fun tree => (Term.ofTree tree).isSome)
      (fun tree => (Term.ofTree tree).isSome)]
  · cases body with
    | leaf _ => simp [AxiomCode.ofTree]
    | node first rest =>
        cases rest with
        | leaf _ => simp [AxiomCode.ofTree]
        | node second third =>
            simp only [AxiomCode.ofTree]
            cases Formula.ofTree first <;>
              cases Term.ofTree second <;>
              cases Term.ofTree third <;> rfl
  · intro tree
    simpa only [cantorTreeOf_code] using cantorFormulaValid_correct (cantorTreeCode tree)
  all_goals intro tree
  all_goals simpa only [cantorTreeOf_code] using cantorTermValid_correct (cantorTreeCode tree)

def cantorArityArgumentsValid (number : Nat) : Bool :=
  cantorNodeShape cantorLeafShape cantorTermArgsValid number

theorem cantorArityArgumentsValid_primrec :
    Primrec cantorArityArgumentsValid := by
  exact (cantorNodeShape_primrec _ _
    cantorLeafShape_primrec cantorTermArgsValid_primrec).of_eq (fun _ => rfl)

theorem cantorArityArgumentsValid_correct (tree : Tree) :
    cantorArityArgumentsValid (cantorTreeCode tree) =
      match tree with
      | .node (.leaf _) arguments => (TermArgs.ofTree arguments).isSome
      | _ => false := by
  cases tree with
  | leaf _ => simp [cantorArityArgumentsValid, cantorNodeShape_correct]
  | node first arguments =>
      cases first with
      | leaf arity =>
          simp [cantorArityArgumentsValid, cantorNodeShape_correct,
            cantorLeafShape_correct, cantorTermArgsValid_correct,
            cantorTreeOf_code]
      | node _ _ =>
          simp [cantorArityArgumentsValid, cantorNodeShape_correct,
            cantorLeafShape_correct]

def cantorPrimitiveCompositionAxiomValid (number : Nat) : Bool :=
  cantorTaggedTripleValid 15
    cantorPRCodeValid cantorPRArgsValid cantorArityArgumentsValid number

theorem cantorPrimitiveCompositionAxiomValid_primrec :
    Primrec cantorPrimitiveCompositionAxiomValid := by
  exact (cantorTaggedTripleValid_primrec 15 _ _ _
    cantorPRCodeValid_primrec cantorPRArgsValid_primrec
    cantorArityArgumentsValid_primrec).of_eq (fun _ => rfl)

theorem cantorPrimitiveCompositionAxiomValid_tag (body : Tree) :
    cantorPrimitiveCompositionAxiomValid
      (cantorTreeCode (.node (.leaf 15) body)) =
      (AxiomCode.ofTree (.node (.leaf 15) body)).isSome := by
  rw [cantorPrimitiveCompositionAxiomValid,
    cantorTaggedTripleValid_correct 15 _ _ _
      (fun tree => (PRCode.ofTree tree).isSome)
      (fun tree => (PRArgs.ofTree tree).isSome)
      (fun tree => match tree with
        | .node (.leaf _) arguments => (TermArgs.ofTree arguments).isSome
        | _ => false)]
  · cases body with
    | leaf _ => simp [AxiomCode.ofTree]
    | node outer rest =>
        cases rest with
        | leaf _ => simp [AxiomCode.ofTree]
        | node inners arityArguments =>
            cases arityArguments with
            | leaf _ => simp [AxiomCode.ofTree]
            | node arity arguments =>
                cases arity with
                | node _ _ => simp [AxiomCode.ofTree]
                | leaf _ =>
                    simp only [AxiomCode.ofTree]
                    cases PRCode.ofTree outer <;>
                      cases PRArgs.ofTree inners <;>
                      cases TermArgs.ofTree arguments <;> rfl
  · intro tree
    simpa only [cantorTreeOf_code] using cantorPRCodeValid_correct (cantorTreeCode tree)
  · intro tree
    simpa only [cantorTreeOf_code] using cantorPRArgsValid_correct (cantorTreeCode tree)
  · exact cantorArityArgumentsValid_correct

def cantorPrimitiveRecursionZeroAxiomValid (number : Nat) : Bool :=
  cantorTaggedTripleValid 16
    cantorPRCodeValid cantorPRCodeValid cantorArityArgumentsValid number

theorem cantorPrimitiveRecursionZeroAxiomValid_primrec :
    Primrec cantorPrimitiveRecursionZeroAxiomValid := by
  exact (cantorTaggedTripleValid_primrec 16 _ _ _
    cantorPRCodeValid_primrec cantorPRCodeValid_primrec
    cantorArityArgumentsValid_primrec).of_eq (fun _ => rfl)

theorem cantorPrimitiveRecursionZeroAxiomValid_tag (body : Tree) :
    cantorPrimitiveRecursionZeroAxiomValid
      (cantorTreeCode (.node (.leaf 16) body)) =
      (AxiomCode.ofTree (.node (.leaf 16) body)).isSome := by
  rw [cantorPrimitiveRecursionZeroAxiomValid,
    cantorTaggedTripleValid_correct 16 _ _ _
      (fun tree => (PRCode.ofTree tree).isSome)
      (fun tree => (PRCode.ofTree tree).isSome)
      (fun tree => match tree with
        | .node (.leaf _) arguments => (TermArgs.ofTree arguments).isSome
        | _ => false)]
  · cases body with
    | leaf _ => simp [AxiomCode.ofTree]
    | node base rest =>
        cases rest with
        | leaf _ => simp [AxiomCode.ofTree]
        | node step arityArguments =>
            cases arityArguments with
            | leaf _ => simp [AxiomCode.ofTree]
            | node arity arguments =>
                cases arity with
                | node _ _ => simp [AxiomCode.ofTree]
                | leaf _ =>
                    simp only [AxiomCode.ofTree]
                    cases PRCode.ofTree base <;>
                      cases PRCode.ofTree step <;>
                      cases TermArgs.ofTree arguments <;> rfl
  · intro tree
    simpa only [cantorTreeOf_code] using cantorPRCodeValid_correct (cantorTreeCode tree)
  · intro tree
    simpa only [cantorTreeOf_code] using cantorPRCodeValid_correct (cantorTreeCode tree)
  · exact cantorArityArgumentsValid_correct

def cantorCounterArgumentsValid (number : Nat) : Bool :=
  cantorNodeShape cantorLeafShape
    (cantorNodeShape cantorTermValid cantorTermArgsValid) number

theorem cantorCounterArgumentsValid_primrec :
    Primrec cantorCounterArgumentsValid := by
  have rest : Primrec (cantorNodeShape cantorTermValid cantorTermArgsValid) :=
    cantorNodeShape_primrec _ _ cantorTermValid_primrec
      cantorTermArgsValid_primrec
  exact (cantorNodeShape_primrec _ _ cantorLeafShape_primrec rest).of_eq
    (fun _ => rfl)

theorem cantorCounterArgumentsValid_correct (tree : Tree) :
    cantorCounterArgumentsValid (cantorTreeCode tree) =
      match tree with
      | .node (.leaf _) (.node counter arguments) =>
          (Term.ofTree counter).isSome && (TermArgs.ofTree arguments).isSome
      | _ => false := by
  cases tree with
  | leaf _ => simp [cantorCounterArgumentsValid, cantorNodeShape_correct]
  | node first rest =>
      cases first with
      | node _ _ =>
          simp [cantorCounterArgumentsValid, cantorNodeShape_correct,
            cantorLeafShape_correct]
      | leaf _ =>
          cases rest with
          | leaf _ =>
              simp [cantorCounterArgumentsValid, cantorNodeShape_correct,
                cantorLeafShape_correct]
          | node counter arguments =>
              simp [cantorCounterArgumentsValid, cantorNodeShape_correct,
                cantorLeafShape_correct, cantorTermValid_correct,
                cantorTermArgsValid_correct, cantorTreeOf_code]

def cantorPrimitiveProjectionAxiomValid (number : Nat) : Bool :=
  cantorTaggedTripleValid 14
    cantorLeafShape cantorLeafShape cantorTermArgsValid number

theorem cantorPrimitiveProjectionAxiomValid_primrec :
    Primrec cantorPrimitiveProjectionAxiomValid := by
  exact (cantorTaggedTripleValid_primrec 14 _ _ _
    cantorLeafShape_primrec cantorLeafShape_primrec
    cantorTermArgsValid_primrec).of_eq (fun _ => rfl)

theorem cantorPrimitiveProjectionAxiomValid_tag (body : Tree) :
    cantorPrimitiveProjectionAxiomValid
      (cantorTreeCode (.node (.leaf 14) body)) =
      (AxiomCode.ofTree (.node (.leaf 14) body)).isSome := by
  rw [cantorPrimitiveProjectionAxiomValid,
    cantorTaggedTripleValid_correct 14 _ _ _
      (fun tree => match tree with | .leaf _ => true | _ => false)
      (fun tree => match tree with | .leaf _ => true | _ => false)
      (fun tree => (TermArgs.ofTree tree).isSome)]
  · cases body with
    | leaf _ => simp [AxiomCode.ofTree]
    | node arity rest =>
        cases arity with
        | node _ _ => cases rest <;> simp [AxiomCode.ofTree]
        | leaf _ =>
            cases rest with
            | leaf _ => simp [AxiomCode.ofTree]
            | node index arguments =>
                cases index with
                | node _ _ => simp [AxiomCode.ofTree]
                | leaf _ =>
                    simp only [AxiomCode.ofTree]
                    cases TermArgs.ofTree arguments <;> rfl
  · exact cantorLeafShape_correct
  · exact cantorLeafShape_correct
  · intro tree
    simpa only [cantorTreeOf_code] using cantorTermArgsValid_correct (cantorTreeCode tree)

def cantorPrimitiveRecursionSuccessorAxiomValid (number : Nat) : Bool :=
  cantorTaggedTripleValid 17
    cantorPRCodeValid cantorPRCodeValid cantorCounterArgumentsValid number

theorem cantorPrimitiveRecursionSuccessorAxiomValid_primrec :
    Primrec cantorPrimitiveRecursionSuccessorAxiomValid := by
  exact (cantorTaggedTripleValid_primrec 17 _ _ _
    cantorPRCodeValid_primrec cantorPRCodeValid_primrec
    cantorCounterArgumentsValid_primrec).of_eq (fun _ => rfl)

theorem cantorPrimitiveRecursionSuccessorAxiomValid_tag (body : Tree) :
    cantorPrimitiveRecursionSuccessorAxiomValid
      (cantorTreeCode (.node (.leaf 17) body)) =
      (AxiomCode.ofTree (.node (.leaf 17) body)).isSome := by
  rw [cantorPrimitiveRecursionSuccessorAxiomValid,
    cantorTaggedTripleValid_correct 17 _ _ _
      (fun tree => (PRCode.ofTree tree).isSome)
      (fun tree => (PRCode.ofTree tree).isSome)
      (fun tree => match tree with
        | .node (.leaf _) (.node counter arguments) =>
            (Term.ofTree counter).isSome && (TermArgs.ofTree arguments).isSome
        | _ => false)]
  · cases body with
    | leaf _ => simp [AxiomCode.ofTree]
    | node base rest =>
        cases rest with
        | leaf _ => simp [AxiomCode.ofTree]
        | node step counterArguments =>
            cases counterArguments with
            | leaf _ => simp [AxiomCode.ofTree]
            | node arity rest =>
                cases arity with
                | node _ _ => simp [AxiomCode.ofTree]
                | leaf _ =>
                    cases rest with
                    | leaf _ => simp [AxiomCode.ofTree]
                    | node counter arguments =>
                        simp only [AxiomCode.ofTree]
                        cases PRCode.ofTree base <;>
                          cases PRCode.ofTree step <;>
                          cases Term.ofTree counter <;>
                          cases TermArgs.ofTree arguments <;> rfl
  · intro tree
    simpa only [cantorTreeOf_code] using cantorPRCodeValid_correct (cantorTreeCode tree)
  · intro tree
    simpa only [cantorTreeOf_code] using cantorPRCodeValid_correct (cantorTreeCode tree)
  · exact cantorCounterArgumentsValid_correct

#print axioms cantorTaggedTripleValid_primrec
#print axioms cantorTaggedTripleValid_correct
#print axioms cantorDistributeAxiomValid_primrec
#print axioms cantorDistributeAxiomValid_tag
#print axioms cantorEqualitySubstitutionAxiomValid_primrec
#print axioms cantorEqualitySubstitutionAxiomValid_tag
#print axioms cantorArityArgumentsValid_primrec
#print axioms cantorArityArgumentsValid_correct
#print axioms cantorPrimitiveCompositionAxiomValid_primrec
#print axioms cantorPrimitiveCompositionAxiomValid_tag
#print axioms cantorPrimitiveRecursionZeroAxiomValid_primrec
#print axioms cantorPrimitiveRecursionZeroAxiomValid_tag
#print axioms cantorCounterArgumentsValid_primrec
#print axioms cantorCounterArgumentsValid_correct
#print axioms cantorPrimitiveProjectionAxiomValid_primrec
#print axioms cantorPrimitiveProjectionAxiomValid_tag
#print axioms cantorPrimitiveRecursionSuccessorAxiomValid_primrec
#print axioms cantorPrimitiveRecursionSuccessorAxiomValid_tag

end Kafes.Aritmetik
