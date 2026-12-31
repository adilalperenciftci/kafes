import Aritmetik.Kuram

namespace Kafes.Aritmetik

theorem TermArgs.value_first (arguments : TermArgs) (environment : Nat → Nat) :
    arguments.first.value environment =
      (arguments.value environment).head?.getD 0 := by
  cases arguments <;> rfl

theorem TermArgs.value_get (arguments : TermArgs) (index : Nat)
    (environment : Nat → Nat) :
    (arguments.get index).value environment =
      ((arguments.value environment)[index]?.getD 0) := by
  induction index generalizing arguments with
  | zero => cases arguments <;> rfl
  | succ index hypothesis =>
      cases arguments with
      | nil => rfl
      | cons head tail => exact hypothesis tail

theorem PRArgs.value_composed (inners : PRArgs) (arguments : TermArgs)
    (environment : Nat → Nat) :
    (inners.composed arguments).value environment =
      inners.eval (arguments.value environment) := by
  cases inners with
  | nil => rfl
  | cons head tail =>
      simp only [PRArgs.composed, TermArgs.value, Term.value,
        PRArgs.eval, PRArgs.value_composed tail arguments environment]
termination_by inners

theorem atSuccessor_environment (environment : Nat → Nat) (counter : Nat) :
    (fun index => (atSuccessor index).value (bind environment counter)) =
      bind environment (counter + 1) := by
  funext index
  cases index <;> rfl

theorem AxiomCode.sound (code : AxiomCode) (environment : Nat → Nat) :
    code.formula.TrueIn environment := by
  cases code with
  | weaken first second =>
      exact fun given _ => given
  | distribute first second third =>
      exact fun both one given => both given (one given)
  | doubleNegation formula =>
      exact Classical.byContradiction
  | equalityReflexive term =>
      rfl
  | equalitySubstitution body first second =>
      intro equal given
      apply (Formula.trueIn_instantiate body second environment).mpr
      rw [← equal]
      exact (Formula.trueIn_instantiate body first environment).mp given
  | universalEliminate body term =>
      exact fun given =>
        (Formula.trueIn_instantiate body term environment).mpr
          (given (term.value environment))
  | universalDistribute first second =>
      exact fun implication premise counter => implication counter (premise counter)
  | zeroNotSuccessor term =>
      change (0 : Nat) = Nat.succ (term.value environment) → False
      intro impossible
      cases impossible
  | successorInjective first second =>
      intro equal
      exact Nat.add_right_cancel equal
  | additionZero term =>
      exact Nat.add_zero _
  | additionSuccessor first second =>
      exact Nat.add_succ _ _
  | multiplicationZero term =>
      exact Nat.mul_zero _
  | multiplicationSuccessor first second =>
      exact Nat.mul_succ _ _
  | primitiveZero arity arguments =>
      rfl
  | primitiveSuccessor arguments =>
      exact congrArg (· + 1) (TermArgs.value_first arguments environment).symm
  | primitiveProjection arity index arguments =>
      exact (TermArgs.value_get arguments index environment).symm
  | primitiveComposition outer inners arity arguments =>
      exact congrArg (PRCode.eval outer)
        (PRArgs.value_composed inners arguments environment).symm
  | primitiveRecursionZero base step arity arguments =>
      rfl
  | primitiveRecursionSuccessor base step arity counter arguments =>
      rfl
  | induction body =>
      change (body.instantiate .zero).TrueIn environment →
        (∀ counter, body.TrueIn (bind environment counter) →
          (body.substitute atSuccessor).TrueIn (bind environment counter)) →
            ∀ counter, body.TrueIn (bind environment counter)
      intro base step counter
      induction counter with
      | zero =>
          exact (Formula.trueIn_instantiate body .zero environment).mp base
      | succ counter hypothesis =>
          have next :=
            (Formula.trueIn_substitute body atSuccessor
              (bind environment counter)).mp (step counter hypothesis)
          rw [atSuccessor_environment] at next
          exact next

theorem Proof.sound (proof : Proof) :
    ∀ formula, proof.conclusion = some formula → formula.TrueInStandard := by
  induction proof with
  | fromAxiom code =>
      intro formula checked environment
      cases Option.some.inj checked
      exact code.sound environment
  | modusPonens implication premise implicationSound premiseSound =>
      intro formula checked environment
      simp only [Proof.conclusion] at checked
      unfold concludeImplication at checked
      split at checked
      · rename_i left right actual leftConclusion rightConclusion
        split at checked
        · rename_i equality
          cases Option.some.inj checked
          exact (implicationSound _ leftConclusion environment)
            (equality ▸ premiseSound _ rightConclusion environment)
        · cases checked
      · cases checked
  | universal inner inductionHypothesis =>
      intro formula checked environment
      simp only [Proof.conclusion] at checked
      cases concluded : inner.conclusion with
      | none => simp [concluded] at checked
      | some body =>
          have same : Formula.universal body = formula :=
            Option.some.inj (by simpa [concluded] using checked)
          cases same
          intro counter
          exact inductionHypothesis body concluded (bind environment counter)

theorem provable_sound {formula : Formula} (proof : Provable formula) :
    formula.TrueInStandard := by
  obtain ⟨witness, checked⟩ := proof
  exact witness.sound formula checked

theorem consistent : ¬ Provable .bottom := by
  intro purported
  exact provable_sound purported (fun _ => 0)

#print axioms AxiomCode.sound
#print axioms Proof.sound
#print axioms consistent

end Kafes.Aritmetik
