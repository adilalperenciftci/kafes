import Aritmetik.CantorDenetciPR

namespace Kafes.Aritmetik

def cantorNegationCode (formula : Nat) : Nat :=
  cantorImplicationCode formula 0

def cantorDoubleNegationCode (formula : Nat) : Nat :=
  cantorImplicationCode
    (cantorImplicationCode (cantorNegationCode formula) 0) formula + 1

def cantorDistributeCode (first middle last : Nat) : Nat :=
  cantorImplicationCode
    (cantorImplicationCode first (cantorImplicationCode middle last))
    (cantorImplicationCode
      (cantorImplicationCode first middle)
      (cantorImplicationCode first last)) + 1

theorem cantorNegationCode_primrec : Primrec cantorNegationCode :=
  (cantorImplicationCode_primrec.comp Primrec.id (Primrec.const 0)).of_eq
    (fun _ => rfl)

theorem cantorDoubleNegationCode_primrec :
    Primrec cantorDoubleNegationCode := by
  have internal : Primrec (fun formula : Nat =>
      cantorImplicationCode (cantorNegationCode formula) 0) :=
    cantorImplicationCode_primrec.comp cantorNegationCode_primrec
      (Primrec.const 0)
  have result : Primrec (fun formula : Nat =>
      cantorImplicationCode
        (cantorImplicationCode (cantorNegationCode formula) 0) formula) :=
    cantorImplicationCode_primrec.comp internal Primrec.id
  exact (Primrec.succ.comp result).of_eq (fun _ => rfl)

theorem cantorDistributeCode_primrec :
    Primrec (fun input : Nat × Nat × Nat =>
      cantorDistributeCode input.1 input.2.1 input.2.2) := by
  have first : Primrec (fun input : Nat × Nat × Nat => input.1) :=
    Primrec.fst
  have middle : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  have last : Primrec (fun input : Nat × Nat × Nat => input.2.2) :=
    Primrec.snd.comp Primrec.snd
  have innerMiddle : Primrec (fun input : Nat × Nat × Nat =>
      cantorImplicationCode input.2.1 input.2.2) :=
    cantorImplicationCode_primrec.comp middle last
  have antecedent : Primrec (fun input : Nat × Nat × Nat =>
      cantorImplicationCode input.1
        (cantorImplicationCode input.2.1 input.2.2)) :=
    cantorImplicationCode_primrec.comp first innerMiddle
  have innerFirst : Primrec (fun input : Nat × Nat × Nat =>
      cantorImplicationCode input.1 input.2.1) :=
    cantorImplicationCode_primrec.comp first middle
  have innerLast : Primrec (fun input : Nat × Nat × Nat =>
      cantorImplicationCode input.1 input.2.2) :=
    cantorImplicationCode_primrec.comp first last
  have consequent : Primrec (fun input : Nat × Nat × Nat =>
      cantorImplicationCode
        (cantorImplicationCode input.1 input.2.1)
        (cantorImplicationCode input.1 input.2.2)) :=
    cantorImplicationCode_primrec.comp innerFirst innerLast
  have total : Primrec (fun input : Nat × Nat × Nat =>
      cantorImplicationCode
        (cantorImplicationCode input.1
          (cantorImplicationCode input.2.1 input.2.2))
        (cantorImplicationCode
          (cantorImplicationCode input.1 input.2.1)
          (cantorImplicationCode input.1 input.2.2))) :=
    cantorImplicationCode_primrec.comp antecedent consequent
  exact (Primrec.succ.comp total).of_eq (fun _ => rfl)

theorem cantorDoubleNegationCode_correct (formula : Formula) :
    cantorDoubleNegationCode formula.cantorCode =
      cantorConclusionCode
        (Proof.fromAxiom (.doubleNegation formula)).conclusion := by
  rfl

theorem cantorDistributeCode_correct
    (first middle last : Formula) :
    cantorDistributeCode first.cantorCode middle.cantorCode last.cantorCode =
      cantorConclusionCode
        (Proof.fromAxiom (.distribute first middle last)).conclusion := by
  rfl

def cantorUniversalFormulaCode (formula : Nat) : Nat :=
  2 * cantorPair 4 formula + 1

theorem cantorUniversalFormulaCode_primrec :
    Primrec cantorUniversalFormulaCode := by
  have paired : Primrec (fun formula : Nat => cantorPair 4 formula) :=
    cantorPair_primrec.comp (Primrec.const 4) Primrec.id
  have doubled : Primrec (fun formula : Nat => 2 * cantorPair 4 formula) :=
    Primrec.nat_mul.comp (Primrec.const 2) paired
  exact (Primrec.succ.comp doubled).of_eq (fun _ => rfl)

theorem cantorUniversalFormulaCode_correct (formula : Formula) :
    cantorUniversalFormulaCode formula.cantorCode =
      (Formula.universal formula).cantorCode := rfl

def cantorUniversalDistributeCode (first second : Nat) : Nat :=
  cantorImplicationCode
    (cantorUniversalFormulaCode (cantorImplicationCode first second))
    (cantorImplicationCode
      (cantorUniversalFormulaCode first)
      (cantorUniversalFormulaCode second)) + 1

theorem cantorUniversalDistributeCode_primrec :
    Primrec₂ cantorUniversalDistributeCode := by
  have antecedent : Primrec₂ (fun first second : Nat =>
      cantorUniversalFormulaCode (cantorImplicationCode first second)) :=
    cantorUniversalFormulaCode_primrec.comp₂ cantorImplicationCode_primrec
  have consequent : Primrec₂ (fun first second : Nat =>
      cantorImplicationCode
        (cantorUniversalFormulaCode first)
        (cantorUniversalFormulaCode second)) :=
    cantorImplicationCode_primrec.comp₂
      (cantorUniversalFormulaCode_primrec.comp₂ Primrec₂.left)
      (cantorUniversalFormulaCode_primrec.comp₂ Primrec₂.right)
  have total : Primrec₂ (fun first second : Nat =>
      cantorImplicationCode
        (cantorUniversalFormulaCode (cantorImplicationCode first second))
        (cantorImplicationCode
          (cantorUniversalFormulaCode first)
          (cantorUniversalFormulaCode second))) :=
    cantorImplicationCode_primrec.comp₂ antecedent consequent
  exact (Primrec.succ.comp₂ total).of_eq (fun _ _ => rfl)

theorem cantorUniversalDistributeCode_correct
    (first second : Formula) :
    cantorUniversalDistributeCode first.cantorCode second.cantorCode =
      cantorConclusionCode
        (Proof.fromAxiom (.universalDistribute first second)).conclusion :=
  rfl

def cantorEqualCode (first second : Nat) : Nat :=
  2 * cantorPair 0 (2 * cantorPair first second + 1) + 1

theorem cantorEqualCode_primrec : Primrec₂ cantorEqualCode := by
  have inner : Primrec₂ (fun first second : Nat =>
      2 * cantorPair first second + 1) :=
    (Primrec.succ.comp₂
      (Primrec.nat_mul.comp₂ (Primrec₂.const 2) cantorPair_primrec)).of_eq
        (fun _ _ => rfl)
  have outer : Primrec₂ (fun first second : Nat =>
      cantorPair 0 (2 * cantorPair first second + 1)) :=
    cantorPair_primrec.comp₂ (Primrec₂.const 0) inner
  exact (Primrec.succ.comp₂
    (Primrec.nat_mul.comp₂ (Primrec₂.const 2) outer)).of_eq (fun _ _ => rfl)

theorem cantorEqualCode_correct (first second : Term) :
    cantorEqualCode (cantorEncode first) (cantorEncode second) =
      (Formula.equal first second).cantorCode := rfl

def cantorReflexiveCode (term : Nat) : Nat :=
  cantorEqualCode term term + 1

theorem cantorReflexiveCode_primrec : Primrec cantorReflexiveCode := by
  have equality : Primrec (fun term : Nat => cantorEqualCode term term) :=
    cantorEqualCode_primrec.comp Primrec.id Primrec.id
  exact (Primrec.succ.comp equality).of_eq (fun _ => rfl)

theorem cantorReflexiveCode_correct (term : Term) :
    cantorReflexiveCode (cantorEncode term) =
      cantorConclusionCode
        (Proof.fromAxiom (.equalityReflexive term)).conclusion := rfl

#print axioms cantorDoubleNegationCode_primrec
#print axioms cantorDistributeCode_primrec
#print axioms cantorDoubleNegationCode_correct
#print axioms cantorDistributeCode_correct
#print axioms cantorUniversalDistributeCode_primrec
#print axioms cantorUniversalDistributeCode_correct
#print axioms cantorReflexiveCode_primrec
#print axioms cantorReflexiveCode_correct

end Kafes.Aritmetik
