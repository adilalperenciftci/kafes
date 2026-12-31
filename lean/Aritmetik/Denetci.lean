import Aritmetik.Saglamlik
import Aritmetik.Kodlama
import Aritmetik.Ornek

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

private def taggedCode (tag : Nat) (body : Tree) : Tree :=
  .node (.leaf tag) body

def AxiomCode.toTree : AxiomCode → Tree
  | .weaken first second =>
      taggedCode 0 (.node first.toTree second.toTree)
  | .distribute first second third =>
      taggedCode 1 (.node first.toTree (.node second.toTree third.toTree))
  | .doubleNegation formula => taggedCode 2 formula.toTree
  | .equalityReflexive term => taggedCode 3 term.toTree
  | .equalitySubstitution body first second =>
      taggedCode 4 (.node body.toTree (.node first.toTree second.toTree))
  | .universalEliminate body term =>
      taggedCode 5 (.node body.toTree term.toTree)
  | .universalDistribute first second =>
      taggedCode 19 (.node first.toTree second.toTree)
  | .zeroNotSuccessor term => taggedCode 6 term.toTree
  | .successorInjective first second =>
      taggedCode 7 (.node first.toTree second.toTree)
  | .additionZero term => taggedCode 8 term.toTree
  | .additionSuccessor first second =>
      taggedCode 9 (.node first.toTree second.toTree)
  | .multiplicationZero term => taggedCode 10 term.toTree
  | .multiplicationSuccessor first second =>
      taggedCode 11 (.node first.toTree second.toTree)
  | .primitiveZero arity arguments =>
      taggedCode 12 (.node (.leaf arity) arguments.toTree)
  | .primitiveSuccessor arguments => taggedCode 13 arguments.toTree
  | .primitiveProjection arity index arguments =>
      taggedCode 14 (.node (.leaf arity) (.node (.leaf index) arguments.toTree))
  | .primitiveComposition outer inners arity arguments =>
      taggedCode 15
        (.node outer.toTree (.node inners.toTree (.node (.leaf arity) arguments.toTree)))
  | .primitiveRecursionZero base step arity arguments =>
      taggedCode 16
        (.node base.toTree (.node step.toTree (.node (.leaf arity) arguments.toTree)))
  | .primitiveRecursionSuccessor base step arity counter arguments =>
      taggedCode 17
        (.node base.toTree (.node step.toTree
          (.node (.leaf arity) (.node counter.toTree arguments.toTree))))
  | .induction body => taggedCode 18 body.toTree

def AxiomCode.ofTree : Tree → Option AxiomCode
  | .node (.leaf 0) (.node first second) =>
      match Formula.ofTree first, Formula.ofTree second with
      | some first, some second => some (.weaken first second)
      | _, _ => none
  | .node (.leaf 1) (.node first (.node second third)) =>
      match Formula.ofTree first, Formula.ofTree second, Formula.ofTree third with
      | some first, some second, some third => some (.distribute first second third)
      | _, _, _ => none
  | .node (.leaf 2) body => (Formula.ofTree body).map .doubleNegation
  | .node (.leaf 3) body => (Term.ofTree body).map .equalityReflexive
  | .node (.leaf 4) (.node body (.node first second)) =>
      match Formula.ofTree body, Term.ofTree first, Term.ofTree second with
      | some body, some first, some second =>
          some (.equalitySubstitution body first second)
      | _, _, _ => none
  | .node (.leaf 5) (.node body term) =>
      match Formula.ofTree body, Term.ofTree term with
      | some body, some term => some (.universalEliminate body term)
      | _, _ => none
  | .node (.leaf 19) (.node first second) =>
      match Formula.ofTree first, Formula.ofTree second with
      | some first, some second => some (.universalDistribute first second)
      | _, _ => none
  | .node (.leaf 6) body => (Term.ofTree body).map .zeroNotSuccessor
  | .node (.leaf 7) (.node first second) =>
      match Term.ofTree first, Term.ofTree second with
      | some first, some second => some (.successorInjective first second)
      | _, _ => none
  | .node (.leaf 8) body => (Term.ofTree body).map .additionZero
  | .node (.leaf 9) (.node first second) =>
      match Term.ofTree first, Term.ofTree second with
      | some first, some second => some (.additionSuccessor first second)
      | _, _ => none
  | .node (.leaf 10) body => (Term.ofTree body).map .multiplicationZero
  | .node (.leaf 11) (.node first second) =>
      match Term.ofTree first, Term.ofTree second with
      | some first, some second => some (.multiplicationSuccessor first second)
      | _, _ => none
  | .node (.leaf 12) (.node (.leaf arity) arguments) =>
      (TermArgs.ofTree arguments).map (.primitiveZero arity)
  | .node (.leaf 13) arguments =>
      (TermArgs.ofTree arguments).map .primitiveSuccessor
  | .node (.leaf 14) (.node (.leaf arity) (.node (.leaf index) arguments)) =>
      (TermArgs.ofTree arguments).map (.primitiveProjection arity index)
  | .node (.leaf 15) (.node outer (.node inners (.node (.leaf arity) arguments))) =>
      match PRCode.ofTree outer, PRArgs.ofTree inners, TermArgs.ofTree arguments with
      | some outer, some inners, some arguments =>
          some (.primitiveComposition outer inners arity arguments)
      | _, _, _ => none
  | .node (.leaf 16) (.node base (.node step (.node (.leaf arity) arguments))) =>
      match PRCode.ofTree base, PRCode.ofTree step, TermArgs.ofTree arguments with
      | some base, some step, some arguments =>
          some (.primitiveRecursionZero base step arity arguments)
      | _, _, _ => none
  | .node (.leaf 17) (.node base (.node step
      (.node (.leaf arity) (.node counter arguments)))) =>
      match PRCode.ofTree base, PRCode.ofTree step, Term.ofTree counter,
          TermArgs.ofTree arguments with
      | some base, some step, some counter, some arguments =>
          some (.primitiveRecursionSuccessor base step arity counter arguments)
      | _, _, _, _ => none
  | .node (.leaf 18) body => (Formula.ofTree body).map .induction
  | _ => none

theorem AxiomCode.ofTree_toTree (code : AxiomCode) :
    AxiomCode.ofTree code.toTree = some code := by
  cases code <;> simp [AxiomCode.toTree, AxiomCode.ofTree, taggedCode,
    Formula.ofTree_toTree, Term.ofTree_toTree, TermArgs.ofTree_toTree,
    PRCode.ofTree_toTree, PRArgs.ofTree_toTree]

instance : Kafes.Sayi.Coded AxiomCode where
  toTree := AxiomCode.toTree
  ofTree := AxiomCode.ofTree
  back := AxiomCode.ofTree_toTree

def Proof.toTree : Proof → Tree
  | .fromAxiom code => taggedCode 0 code.toTree
  | .modusPonens first second => taggedCode 1 (.node first.toTree second.toTree)
  | .universal inner => taggedCode 2 inner.toTree

def Proof.ofTree : Tree → Option Proof
  | .node (.leaf 0) body => (AxiomCode.ofTree body).map .fromAxiom
  | .node (.leaf 1) (.node first second) =>
      match Proof.ofTree first, Proof.ofTree second with
      | some first, some second => some (.modusPonens first second)
      | _, _ => none
  | .node (.leaf 2) body => (Proof.ofTree body).map .universal
  | _ => none

theorem Proof.ofTree_toTree (proof : Proof) :
    Proof.ofTree proof.toTree = some proof := by
  induction proof with
  | fromAxiom code =>
      simp [Proof.toTree, Proof.ofTree, taggedCode, AxiomCode.ofTree_toTree]
  | modusPonens first second firstHypothesis secondHypothesis =>
      simp [Proof.toTree, Proof.ofTree, taggedCode,
        firstHypothesis, secondHypothesis]
  | universal inner hypothesis =>
      simp [Proof.toTree, Proof.ofTree, taggedCode, hypothesis]

instance : Kafes.Sayi.Coded Proof where
  toTree := Proof.toTree
  ofTree := Proof.ofTree
  back := Proof.ofTree_toTree

def AxiomCode.code (code : AxiomCode) : Nat := Kafes.Sayi.code code
def Proof.code (proof : Proof) : Nat := Kafes.Sayi.code proof
def Proof.decode (number : Nat) : Option Proof := Kafes.Sayi.decode Proof number

theorem Proof.decode_code (proof : Proof) :
    Proof.decode proof.code = some proof := Kafes.Sayi.decode_code proof

theorem Proof.code_injective {first second : Proof}
    (same : first.code = second.code) : first = second :=
  Kafes.Sayi.code_injective same

def chk (proofCode formulaCode : Nat) : Bool :=
  match Proof.decode proofCode with
  | some proof =>
      match proof.conclusion with
      | some formula => decide (formula.code = formulaCode)
      | none => false
  | none => false

theorem chk_code (proof : Proof) (formula : Formula)
    (concluded : proof.conclusion = some formula) :
    chk proof.code formula.code = true := by
  simp [chk, Proof.decode_code, concluded]

theorem chk_iff (proofCode : Nat) (formula : Formula) :
    chk proofCode formula.code = true ↔
      ∃ proof, Proof.decode proofCode = some proof ∧
        proof.conclusion = some formula := by
  constructor
  · intro checked
    cases decoded : Proof.decode proofCode with
    | none => simp [chk, decoded] at checked
    | some proof =>
        cases concluded : proof.conclusion with
        | none => simp [chk, decoded, concluded] at checked
        | some actual =>
            have sameCode : actual.code = formula.code := by
              simpa only [chk, decoded, concluded, decide_eq_true_eq] using checked
            exact ⟨proof, rfl,
              concluded.trans (congrArg some (Formula.code_injective sameCode))⟩
  · rintro ⟨proof, decoded, concluded⟩
    simp [chk, decoded, concluded]

theorem numeric_provable_iff (formula : Formula) :
    (∃ number : Nat, chk number formula.code = true) ↔ Provable formula := by
  constructor
  · rintro ⟨number, checked⟩
    obtain ⟨proof, _, concluded⟩ := (chk_iff number formula).mp checked
    exact ⟨proof, concluded⟩
  · rintro ⟨proof, concluded⟩
    exact ⟨proof.code, chk_code proof formula concluded⟩

theorem numeric_sound {formula : Formula}
    (checked : ∃ number : Nat, chk number formula.code = true) :
    formula.TrueInStandard :=
  provable_sound ((numeric_provable_iff formula).mp checked)

theorem numeric_consistent :
    ∀ number, chk number Formula.bottom.code = false := by
  intro number
  cases accepted : chk number Formula.bottom.code with
  | false => rfl
  | true =>
      exact False.elim (consistent ((numeric_provable_iff .bottom).mp ⟨number, accepted⟩))

theorem additionProof_checked (first second : Nat) :
    chk (additionProof first second).code
      (Formula.equal (.add (numeral first) (numeral second))
        (numeral (first + second))).code = true :=
  chk_code _ _ (additionProof_conclusion first second)

#print axioms Proof.decode_code
#print axioms chk_iff
#print axioms numeric_sound
#print axioms numeric_consistent
#print axioms additionProof_checked

end Kafes.Aritmetik
