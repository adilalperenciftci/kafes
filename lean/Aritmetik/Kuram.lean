import Aritmetik.Sozdizimi

namespace Kafes.Aritmetik

def TermArgs.first : TermArgs → Term
  | .nil => .zero
  | .cons head _ => head

def TermArgs.get (arguments : TermArgs) : Nat → Term
  | 0 => arguments.first
  | index + 1 =>
      match arguments with
      | .nil => .zero
      | .cons _ tail => tail.get index

def PRArgs.composed (inners : PRArgs) (arguments : TermArgs) : TermArgs :=
  match inners with
  | .nil => .nil
  | .cons head tail => .cons (.call head arguments) (tail.composed arguments)

def atSuccessor : Nat → Term
  | 0 => .successor (.bound 0)
  | index + 1 => .bound (index + 1)

def inductionSchema (body : Formula) : Formula :=
  .implies (body.instantiate .zero)
    (.implies (.universal (.implies body (body.substitute atSuccessor)))
      (.universal body))

inductive AxiomCode where
  | weaken (first second : Formula)
  | distribute (first second third : Formula)
  | doubleNegation (formula : Formula)
  | equalityReflexive (term : Term)
  | equalitySubstitution (body : Formula) (first second : Term)
  | universalEliminate (body : Formula) (term : Term)
  | universalDistribute (first second : Formula)
  | zeroNotSuccessor (term : Term)
  | successorInjective (first second : Term)
  | additionZero (term : Term)
  | additionSuccessor (first second : Term)
  | multiplicationZero (term : Term)
  | multiplicationSuccessor (first second : Term)
  | primitiveZero (arity : Nat) (arguments : TermArgs)
  | primitiveSuccessor (arguments : TermArgs)
  | primitiveProjection (arity index : Nat) (arguments : TermArgs)
  | primitiveComposition (outer : PRCode) (inners : PRArgs) (arity : Nat)
      (arguments : TermArgs)
  | primitiveRecursionZero (base step : PRCode) (arity : Nat)
      (arguments : TermArgs)
  | primitiveRecursionSuccessor (base step : PRCode) (arity : Nat)
      (counter : Term) (arguments : TermArgs)
  | induction (body : Formula)
  deriving Repr

def AxiomCode.formula : AxiomCode → Formula
  | .weaken first second =>
      .implies first (.implies second first)
  | .distribute first second third =>
      .implies (.implies first (.implies second third))
        (.implies (.implies first second) (.implies first third))
  | .doubleNegation formula =>
      .implies (.implies (.implies formula .bottom) .bottom) formula
  | .equalityReflexive term => .equal term term
  | .equalitySubstitution body first second =>
      .implies (.equal first second)
        (.implies (body.instantiate first) (body.instantiate second))
  | .universalEliminate body term =>
      .implies (.universal body) (body.instantiate term)
  | .universalDistribute first second =>
      .implies (.universal (.implies first second))
        (.implies (.universal first) (.universal second))
  | .zeroNotSuccessor term =>
      Formula.negate (.equal .zero (.successor term))
  | .successorInjective first second =>
      .implies (.equal (.successor first) (.successor second)) (.equal first second)
  | .additionZero term => .equal (.add term .zero) term
  | .additionSuccessor first second =>
      .equal (.add first (.successor second)) (.successor (.add first second))
  | .multiplicationZero term => .equal (.multiply term .zero) .zero
  | .multiplicationSuccessor first second =>
      .equal (.multiply first (.successor second))
        (.add (.multiply first second) first)
  | .primitiveZero arity arguments =>
      .equal (.call (.zero arity) arguments) .zero
  | .primitiveSuccessor arguments =>
      .equal (.call .successor arguments) (.successor arguments.first)
  | .primitiveProjection arity index arguments =>
      .equal (.call (.projection arity index) arguments) (arguments.get index)
  | .primitiveComposition outer inners arity arguments =>
      .equal (.call (.composition outer inners arity) arguments)
        (.call outer (inners.composed arguments))
  | .primitiveRecursionZero base step arity arguments =>
      .equal (.call (.recursion base step arity) (.cons .zero arguments))
        (.call base arguments)
  | .primitiveRecursionSuccessor base step arity counter arguments =>
      .equal
        (.call (.recursion base step arity) (.cons (.successor counter) arguments))
        (.call step (.cons counter
          (.cons (.call (.recursion base step arity) (.cons counter arguments))
            arguments)))
  | .induction body => inductionSchema body

inductive Proof where
  | fromAxiom (code : AxiomCode)
  | modusPonens (implication premise : Proof)
  | universal (inner : Proof)
  deriving Repr

def concludeImplication (implication premise : Option Formula) : Option Formula :=
  match implication, premise with
  | some (.implies expected result), some actual =>
      if expected = actual then some result else none
  | _, _ => none

def Proof.conclusion : Proof → Option Formula
  | .fromAxiom code => some code.formula
  | .modusPonens implication premise =>
      concludeImplication implication.conclusion premise.conclusion
  | .universal inner => inner.conclusion.map Formula.universal

def Provable (formula : Formula) : Prop :=
  ∃ proof : Proof, proof.conclusion = some formula

end Kafes.Aritmetik
