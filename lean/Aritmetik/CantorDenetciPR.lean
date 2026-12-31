import Aritmetik.KodDonusum

namespace Kafes.Aritmetik

def cantorConclusionCode : Option Formula → Nat
  | none => 0
  | some formula => formula.cantorCode + 1

def cantorModusPonensCode (implication premise : Nat) : Nat :=
  let formulaCode := implication - 1
  let bodyCode := cantorRight (formulaCode / 2)
  if implication = 0 then 0
  else if premise = 0 then 0
  else if formulaCode % 2 = 0 then 0
  else if cantorLeft (formulaCode / 2) = 2 then
    if bodyCode % 2 = 0 then 0
    else if cantorLeft (bodyCode / 2) = premise - 1 then
      cantorRight (bodyCode / 2) + 1
    else 0
  else 0

#guard cantorModusPonensCode 16 1 == 1
#guard cantorModusPonensCode 16 0 == 0
#guard cantorModusPonensCode 0 1 == 0
#guard decide (Formula.ofTree (cantorTreeOf 2) = none)
#guard cantorModusPonensCode
  (2 * cantorPair 2 (2 * cantorPair 2 0 + 1) + 2) 3 == 1

theorem cantorCode_implies (antecedent consequent : Formula) :
    (Formula.implies antecedent consequent).cantorCode =
      2 * cantorPair 2
        (2 * cantorPair antecedent.cantorCode consequent.cantorCode + 1) + 1 :=
  rfl

theorem cantorCode_equal (first second : Term) :
    (Formula.equal first second).cantorCode =
      2 * cantorPair 0
        (2 * cantorPair (cantorEncode first) (cantorEncode second) + 1) + 1 :=
  rfl

theorem cantorCode_universal (body : Formula) :
    (Formula.universal body).cantorCode =
      2 * cantorPair 4 body.cantorCode + 1 :=
  rfl

def cantorImplicationCode (antecedent consequent : Nat) : Nat :=
  2 * cantorPair 2 (2 * cantorPair antecedent consequent + 1) + 1

theorem cantorImplicationCode_primrec : Primrec₂ cantorImplicationCode := by
  have body : Primrec₂ (fun antecedent consequent : Nat =>
      2 * cantorPair antecedent consequent + 1) :=
    (Primrec.succ.comp₂
      (Primrec.nat_mul.comp₂ (Primrec₂.const 2) cantorPair_primrec)).of_eq
        (fun _ _ => rfl)
  have outer : Primrec₂ (fun antecedent consequent : Nat =>
      cantorPair 2 (2 * cantorPair antecedent consequent + 1)) :=
    cantorPair_primrec.comp₂ (Primrec₂.const 2) body
  exact (Primrec.succ.comp₂
    (Primrec.nat_mul.comp₂ (Primrec₂.const 2) outer)).of_eq (fun _ _ => rfl)

theorem cantorImplicationCode_correct (antecedent consequent : Formula) :
    cantorImplicationCode antecedent.cantorCode consequent.cantorCode =
      (Formula.implies antecedent consequent).cantorCode :=
  (cantorCode_implies antecedent consequent).symm

def cantorWeakenCode (antecedent consequent : Nat) : Nat :=
  cantorImplicationCode antecedent
    (cantorImplicationCode consequent antecedent) + 1

theorem cantorWeakenCode_primrec : Primrec₂ cantorWeakenCode := by
  have inner : Primrec₂ (fun antecedent consequent : Nat =>
      cantorImplicationCode consequent antecedent) :=
    cantorImplicationCode_primrec.comp₂ Primrec₂.right Primrec₂.left
  have combined : Primrec₂ (fun antecedent consequent : Nat =>
      cantorImplicationCode antecedent
        (cantorImplicationCode consequent antecedent)) :=
    cantorImplicationCode_primrec.comp₂ Primrec₂.left inner
  exact (Primrec.succ.comp₂ combined).of_eq (fun _ _ => rfl)

theorem cantorWeakenCode_correct (antecedent consequent : Formula) :
    cantorWeakenCode antecedent.cantorCode consequent.cantorCode =
      cantorConclusionCode
        (Proof.fromAxiom (.weaken antecedent consequent)).conclusion := by
  change cantorWeakenCode antecedent.cantorCode consequent.cantorCode =
    (Formula.implies antecedent (Formula.implies consequent antecedent)).cantorCode + 1
  unfold cantorWeakenCode
  rw [cantorImplicationCode_correct consequent antecedent,
    cantorImplicationCode_correct antecedent (Formula.implies consequent antecedent)]

private theorem doublePlusOne_half (number : Nat) :
    (2 * number + 1) / 2 = number := by omega

private theorem cantorModusPonensCode_implies (expected result : Formula)
    (premise : Nat) :
    cantorModusPonensCode
      ((Formula.implies expected result).cantorCode + 1) (premise + 1) =
      if expected.cantorCode = premise then result.cantorCode + 1 else 0 := by
  rw [cantorCode_implies]
  simp [cantorModusPonensCode, doublePlusOne_half,
    cantorLeft_pair, cantorRight_pair]

private theorem cantorModusPonensCode_equal (first second : Term)
    (premise : Nat) :
    cantorModusPonensCode
      ((Formula.equal first second).cantorCode + 1) (premise + 1) = 0 := by
  rw [cantorCode_equal]
  simp [cantorModusPonensCode, doublePlusOne_half,
    cantorLeft_pair]

private theorem cantorModusPonensCode_universal (body : Formula)
    (premise : Nat) :
    cantorModusPonensCode
      ((Formula.universal body).cantorCode + 1) (premise + 1) = 0 := by
  rw [cantorCode_universal]
  simp [cantorModusPonensCode, doublePlusOne_half,
    cantorLeft_pair]

theorem cantorModusPonensCode_correct
    (implication premise : Option Formula) :
    cantorModusPonensCode (cantorConclusionCode implication)
      (cantorConclusionCode premise) =
        cantorConclusionCode (concludeImplication implication premise) := by
  cases implication with
  | none => simp [cantorConclusionCode, cantorModusPonensCode, concludeImplication]
  | some implication =>
      cases premise with
      | none => simp [cantorConclusionCode, cantorModusPonensCode, concludeImplication]
      | some premise =>
          cases implication with
          | bottom =>
              have bottomCode : Formula.bottom.cantorCode = 0 := rfl
              simp [cantorConclusionCode, cantorModusPonensCode,
                concludeImplication, bottomCode]
          | equal first second =>
              simpa [cantorConclusionCode, concludeImplication] using
                cantorModusPonensCode_equal first second premise.cantorCode
          | universal body =>
              simpa [cantorConclusionCode, concludeImplication] using
                cantorModusPonensCode_universal body premise.cantorCode
          | implies expected result =>
              simp only [cantorConclusionCode]
              rw [cantorModusPonensCode_implies]
              by_cases same : expected = premise
              · subst premise
                simp [concludeImplication]
              · have distinct : expected.cantorCode ≠ premise.cantorCode :=
                  fun equalCodes => same (Formula.cantorCode_injective equalCodes)
                simp [concludeImplication, same, distinct]

def cantorUniversalCode (inner : Nat) : Nat :=
  if inner = 0 then 0 else 2 * cantorPair 4 (inner - 1) + 2

#guard cantorUniversalCode 0 == 0
#guard cantorUniversalCode 1 == 22

theorem cantorUniversalCode_primrec : Primrec cantorUniversalCode := by
  have predecessor : Primrec (fun inner : Nat => inner - 1) :=
    Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  have paired : Primrec (fun inner : Nat => cantorPair 4 (inner - 1)) :=
    cantorPair_primrec.comp (Primrec.const 4) predecessor
  have doubled : Primrec (fun inner : Nat => 2 * cantorPair 4 (inner - 1)) :=
    Primrec.nat_mul.comp (Primrec.const 2) paired
  have result : Primrec (fun inner : Nat =>
      2 * cantorPair 4 (inner - 1) + 2) :=
    Primrec.nat_add.comp doubled (Primrec.const 2)
  have empty : PrimrecPred (fun inner : Nat => inner = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  exact (Primrec.ite empty (Primrec.const 0) result).of_eq (fun _ => rfl)

theorem cantorUniversalCode_correct (inner : Option Formula) :
    cantorUniversalCode (cantorConclusionCode inner) =
      cantorConclusionCode (inner.map Formula.universal) := by
  cases inner with
  | none => rfl
  | some formula =>
      simp [cantorUniversalCode, cantorConclusionCode, cantorCode_universal]

def cantorCheckConclusion (conclusionCode formulaCode : Nat) : Bool :=
  decide (conclusionCode = formulaCode + 1)

theorem cantorCheckConclusion_primrec : Primrec₂ cantorCheckConclusion := by
  have targetCode : Primrec (fun input : Nat × Nat => input.2 + 1) :=
    Primrec.succ.comp Primrec.snd
  have same : PrimrecPred (fun input : Nat × Nat =>
      input.1 = input.2 + 1) :=
    Primrec.eq.comp Primrec.fst targetCode
  exact (same.decide.to₂).of_eq (fun _ _ => rfl)

def cantorProofConclusionCode (proofCode : Nat) : Nat :=
  cantorConclusionCode ((Proof.cantorDecode proofCode).bind Proof.conclusion)

theorem cantorProofConclusionCode_at_code (proof : Proof) :
    cantorProofConclusionCode proof.cantorCode =
      cantorConclusionCode proof.conclusion := by
  simp [cantorProofConclusionCode, Proof.cantorDecode_code]

theorem chkCantor_numeric_raw (proofCode formulaCode : Nat) :
    chkCantor proofCode formulaCode =
      cantorCheckConclusion (cantorProofConclusionCode proofCode) formulaCode := by
  cases decoded : Proof.cantorDecode proofCode with
  | none =>
      simp [chkCantor, cantorCheckConclusion, cantorProofConclusionCode,
        cantorConclusionCode, decoded]
  | some proof =>
      cases concluded : proof.conclusion with
      | none =>
          simp [chkCantor, cantorCheckConclusion, cantorProofConclusionCode,
            cantorConclusionCode, decoded, concluded]
      | some formula =>
          simp [chkCantor, cantorCheckConclusion, cantorProofConclusionCode,
            cantorConclusionCode, decoded, concluded]

theorem chkCantor_primrec_of_conclusion
    (conclusionPrimitive : Primrec cantorProofConclusionCode) :
    Primrec₂ chkCantor := by
  have first : Primrec₂ (fun proofCode (_ : Nat) =>
      cantorProofConclusionCode proofCode) :=
    conclusionPrimitive.comp₂ Primrec₂.left
  have combined : Primrec₂ (fun proofCode formulaCode : Nat =>
      cantorCheckConclusion (cantorProofConclusionCode proofCode) formulaCode) :=
    cantorCheckConclusion_primrec.comp₂ first Primrec₂.right
  exact combined.of_eq (fun proofCode formulaCode =>
    (chkCantor_numeric_raw proofCode formulaCode).symm)

theorem proof_decode_of_cantorToBitCode (number : Nat) :
    Proof.decode (cantorToBitCode number) = Proof.cantorDecode number := by
  simp only [Proof.decode, Kafes.Sayi.decode, Proof.cantorDecode,
    cantorDecode, cantorToBitCode_correct, Kafes.Sayi.treeOf_code]

theorem cantorToBitCode_injective : Function.Injective cantorToBitCode := by
  intro first second same
  rw [cantorToBitCode_correct, cantorToBitCode_correct] at same
  have trees : cantorTreeOf first = cantorTreeOf second := by
    have equality := congrArg Kafes.Sayi.treeOf same
    simpa only [Kafes.Sayi.treeOf_code] using equality
  calc
    first = cantorTreeCode (cantorTreeOf first) := (cantorTreeCode_of first).symm
    _ = cantorTreeCode (cantorTreeOf second) := congrArg cantorTreeCode trees
    _ = second := cantorTreeCode_of second

theorem chkCantor_toBitCode (proofCode formulaCode : Nat) :
    chkCantor proofCode formulaCode =
      chk (cantorToBitCode proofCode) (cantorToBitCode formulaCode) := by
  cases decoded : Proof.cantorDecode proofCode with
  | none =>
      simp [chkCantor, chk, proof_decode_of_cantorToBitCode, decoded]
  | some proof =>
      cases concluded : proof.conclusion with
      | none =>
          simp [chkCantor, chk, proof_decode_of_cantorToBitCode,
            decoded, concluded]
      | some formula =>
          have same : formula.cantorCode = formulaCode ↔
              formula.code = cantorToBitCode formulaCode := by
            constructor
            · rintro rfl
              exact (cantorToBitCode_of_formula formula).symm
            · intro equalCodes
              apply cantorToBitCode_injective
              rw [cantorToBitCode_of_formula]
              exact equalCodes
          simp [chkCantor, chk, proof_decode_of_cantorToBitCode,
            decoded, concluded, same]

theorem chkCantor_primrec_of_chk (bitPrimitive : Primrec₂ chk) :
    Primrec₂ chkCantor := by
  have convertedProof : Primrec₂ (fun proofCode (_ : Nat) =>
      cantorToBitCode proofCode) :=
    cantorToBitCode_primrec.comp₂ Primrec₂.left
  have convertedFormula : Primrec₂ (fun (_ : Nat) formulaCode =>
      cantorToBitCode formulaCode) :=
    cantorToBitCode_primrec.comp₂ Primrec₂.right
  have combined : Primrec₂ (fun proofCode formulaCode : Nat =>
      chk (cantorToBitCode proofCode) (cantorToBitCode formulaCode)) :=
    bitPrimitive.comp₂ convertedProof convertedFormula
  exact combined.of_eq (fun proofCode formulaCode =>
    (chkCantor_toBitCode proofCode formulaCode).symm)

theorem chkCantor_code_numeric (proof : Proof) (formulaCode : Nat) :
    chkCantor proof.cantorCode formulaCode =
      decide (cantorConclusionCode proof.conclusion = formulaCode + 1) := by
  simp only [chkCantor, Proof.cantorDecode_code]
  cases concluded : proof.conclusion with
  | none => simp [cantorConclusionCode]
  | some formula => simp [cantorConclusionCode]

theorem chkCantor_weaken_step (antecedent consequent : Formula)
    (formulaCode : Nat) :
    chkCantor (Proof.fromAxiom (.weaken antecedent consequent)).cantorCode formulaCode =
      cantorCheckConclusion
        (cantorWeakenCode antecedent.cantorCode consequent.cantorCode)
        formulaCode := by
  simp only [cantorCheckConclusion, chkCantor_code_numeric,
    cantorWeakenCode_correct]

theorem chkCantor_modusPonens_step (implication premise : Proof)
    (formulaCode : Nat) :
    chkCantor (Proof.modusPonens implication premise).cantorCode formulaCode =
      decide (cantorModusPonensCode
        (cantorConclusionCode implication.conclusion)
        (cantorConclusionCode premise.conclusion) = formulaCode + 1) := by
  rw [chkCantor_code_numeric]
  change decide (cantorConclusionCode
    (concludeImplication implication.conclusion premise.conclusion) =
      formulaCode + 1) = _
  rw [← cantorModusPonensCode_correct]

theorem chkCantor_universal_step (inner : Proof) (formulaCode : Nat) :
    chkCantor (Proof.universal inner).cantorCode formulaCode =
      decide (cantorUniversalCode
        (cantorConclusionCode inner.conclusion) = formulaCode + 1) := by
  rw [chkCantor_code_numeric]
  change decide (cantorConclusionCode (inner.conclusion.map Formula.universal) =
    formulaCode + 1) = _
  rw [← cantorUniversalCode_correct]

theorem cantorModusPonensCode_primrec : Primrec₂ cantorModusPonensCode := by
  have formulaCode : Primrec (fun input : Nat × Nat => input.1 - 1) :=
    Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
  have half : Primrec (fun input : Nat × Nat => (input.1 - 1) / 2) :=
    Primrec.nat_div.comp formulaCode (Primrec.const 2)
  have bodyCode : Primrec (fun input : Nat × Nat =>
      cantorRight ((input.1 - 1) / 2)) :=
    cantorRight_primrec.comp half
  have bodyHalf : Primrec (fun input : Nat × Nat =>
      cantorRight ((input.1 - 1) / 2) / 2) :=
    Primrec.nat_div.comp bodyCode (Primrec.const 2)
  have result : Primrec (fun input : Nat × Nat =>
      cantorRight (cantorRight ((input.1 - 1) / 2) / 2) + 1) :=
    Primrec.succ.comp (cantorRight_primrec.comp bodyHalf)
  have given : Primrec (fun input : Nat × Nat => input.2 - 1) :=
    Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)
  have matched : PrimrecPred (fun input : Nat × Nat =>
      cantorLeft (cantorRight ((input.1 - 1) / 2) / 2) = input.2 - 1) :=
    Primrec.eq.comp (cantorLeft_primrec.comp bodyHalf) given
  have bodyEven : PrimrecPred (fun input : Nat × Nat =>
      cantorRight ((input.1 - 1) / 2) % 2 = 0) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp bodyCode (Primrec.const 2)) (Primrec.const 0)
  have header : PrimrecPred (fun input : Nat × Nat =>
      cantorLeft ((input.1 - 1) / 2) = 2) :=
    Primrec.eq.comp (cantorLeft_primrec.comp half) (Primrec.const 2)
  have formulaEven : PrimrecPred (fun input : Nat × Nat =>
      (input.1 - 1) % 2 = 0) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp formulaCode (Primrec.const 2)) (Primrec.const 0)
  have premiseEmpty : PrimrecPred (fun input : Nat × Nat => input.2 = 0) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 0)
  have implicationEmpty : PrimrecPred (fun input : Nat × Nat => input.1 = 0) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 0)
  exact ((Primrec.ite implicationEmpty (Primrec.const 0)
    (Primrec.ite premiseEmpty (Primrec.const 0)
      (Primrec.ite formulaEven (Primrec.const 0)
        (Primrec.ite header
          (Primrec.ite bodyEven (Primrec.const 0)
            (Primrec.ite matched result (Primrec.const 0)))
          (Primrec.const 0))))).to₂).of_eq (fun _ _ => rfl)

#print axioms cantorModusPonensCode_primrec
#print axioms cantorModusPonensCode_correct
#print axioms cantorUniversalCode_primrec
#print axioms cantorUniversalCode_correct
#print axioms cantorImplicationCode_primrec
#print axioms cantorWeakenCode_primrec
#print axioms cantorWeakenCode_correct
#print axioms cantorCheckConclusion_primrec
#print axioms chkCantor_numeric_raw
#print axioms chkCantor_primrec_of_conclusion
#print axioms chkCantor_toBitCode
#print axioms chkCantor_primrec_of_chk
#print axioms chkCantor_weaken_step
#print axioms chkCantor_modusPonens_step
#print axioms chkCantor_universal_step

end Kafes.Aritmetik
