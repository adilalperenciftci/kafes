import Aritmetik.Cantor
import Aritmetik.Denetci

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

def cantorTreeCode : Tree → Nat
  | .leaf value => 2 * value
  | .node first second =>
      2 * cantorPair (cantorTreeCode first) (cantorTreeCode second) + 1

def cantorTreeOf (number : Nat) : Tree :=
  if number % 2 = 0 then .leaf (number / 2)
  else .node (cantorTreeOf (cantorLeft (number / 2)))
    (cantorTreeOf (cantorRight (number / 2)))
termination_by number
decreasing_by
  · have bound := cantorLeft_le (number / 2)
    omega
  · have bound := cantorRight_le (number / 2)
    omega

theorem cantorTreeOf_code (tree : Tree) :
    cantorTreeOf (cantorTreeCode tree) = tree := by
  induction tree with
  | leaf value =>
      rw [cantorTreeCode, cantorTreeOf]
      have even : 2 * value % 2 = 0 := by omega
      have half : 2 * value / 2 = value := by omega
      simp [even, half]
  | node first second firstHypothesis secondHypothesis =>
      rw [cantorTreeCode, cantorTreeOf]
      have odd : ¬(2 * cantorPair (cantorTreeCode first)
          (cantorTreeCode second) + 1) % 2 = 0 := by omega
      have half : (2 * cantorPair (cantorTreeCode first)
          (cantorTreeCode second) + 1) / 2 =
          cantorPair (cantorTreeCode first) (cantorTreeCode second) := by omega
      rw [ite_eq_right odd, half, cantorLeft_pair, cantorRight_pair,
        firstHypothesis, secondHypothesis]

theorem cantorTreeCode_of (number : Nat) :
    cantorTreeCode (cantorTreeOf number) = number := by
  induction number using Nat.strongRecOn with
  | ind number hypothesis =>
      by_cases even : number % 2 = 0
      · rw [cantorTreeOf]
        simp only [even, ↓reduceIte, cantorTreeCode]
        omega
      · have half : number / 2 < number := by omega
        have smallerLeft : cantorLeft (number / 2) < number :=
          lt_of_le_of_lt (cantorLeft_le _) half
        have smallerRight : cantorRight (number / 2) < number :=
          lt_of_le_of_lt (cantorRight_le _) half
        rw [cantorTreeOf]
        simp only [even, ↓reduceIte, cantorTreeCode,
          hypothesis _ smallerLeft, hypothesis _ smallerRight,
          cantorPair_left_right]
        omega

def cantorEncode {α : Type} [Kafes.Sayi.Coded α] (value : α) : Nat :=
  cantorTreeCode (Kafes.Sayi.Coded.toTree value)

def cantorDecode (α : Type) [Kafes.Sayi.Coded α] (number : Nat) : Option α :=
  Kafes.Sayi.Coded.ofTree (cantorTreeOf number)

theorem cantorDecode_encode {α : Type} [Kafes.Sayi.Coded α] (value : α) :
    cantorDecode α (cantorEncode value) = some value := by
  unfold cantorDecode cantorEncode
  rw [cantorTreeOf_code, Kafes.Sayi.Coded.back]

theorem cantorEncode_injective {α : Type} [Kafes.Sayi.Coded α]
    {first second : α} (same : cantorEncode first = cantorEncode second) :
    first = second := by
  have decoded := congrArg (cantorDecode α) same
  rw [cantorDecode_encode, cantorDecode_encode] at decoded
  exact Option.some.inj decoded

def Formula.cantorCode (formula : Formula) : Nat := cantorEncode formula
def Proof.cantorCode (proof : Proof) : Nat := cantorEncode proof
def Proof.cantorDecode (number : Nat) : Option Proof :=
  Kafes.Aritmetik.cantorDecode Proof number

theorem Formula.cantorCode_injective {first second : Formula}
    (same : first.cantorCode = second.cantorCode) : first = second :=
  cantorEncode_injective same

theorem Proof.cantorDecode_code (proof : Proof) :
    Proof.cantorDecode proof.cantorCode = some proof :=
  Kafes.Aritmetik.cantorDecode_encode proof

def chkCantor (proofCode formulaCode : Nat) : Bool :=
  match Proof.cantorDecode proofCode with
  | some proof =>
      match proof.conclusion with
      | some formula => decide (formula.cantorCode = formulaCode)
      | none => false
  | none => false

theorem chkCantor_code (proof : Proof) (formula : Formula)
    (concluded : proof.conclusion = some formula) :
    chkCantor proof.cantorCode formula.cantorCode = true := by
  simp [chkCantor, Proof.cantorDecode_code, concluded]

theorem chkCantor_iff (proofCode : Nat) (formula : Formula) :
    chkCantor proofCode formula.cantorCode = true ↔
      ∃ proof, Proof.cantorDecode proofCode = some proof ∧
        proof.conclusion = some formula := by
  constructor
  · intro checked
    cases decoded : Proof.cantorDecode proofCode with
    | none => simp [chkCantor, decoded] at checked
    | some proof =>
        cases concluded : proof.conclusion with
        | none => simp [chkCantor, decoded, concluded] at checked
        | some actual =>
            have sameCode : actual.cantorCode = formula.cantorCode := by
              simpa only [chkCantor, decoded, concluded, decide_eq_true_eq] using checked
            exact ⟨proof, rfl,
              concluded.trans (congrArg some
                (Formula.cantorCode_injective sameCode))⟩
  · rintro ⟨proof, decoded, concluded⟩
    simp [chkCantor, decoded, concluded]

theorem cantor_numeric_provable_iff (formula : Formula) :
    (∃ number : Nat, chkCantor number formula.cantorCode = true) ↔
      Provable formula := by
  constructor
  · rintro ⟨number, checked⟩
    obtain ⟨proof, _, concluded⟩ := (chkCantor_iff number formula).mp checked
    exact ⟨proof, concluded⟩
  · rintro ⟨proof, concluded⟩
    exact ⟨proof.cantorCode, chkCantor_code proof formula concluded⟩

theorem cantor_numeric_consistent :
    ∀ number, chkCantor number Formula.bottom.cantorCode = false := by
  intro number
  cases accepted : chkCantor number Formula.bottom.cantorCode with
  | false => rfl
  | true =>
      exact False.elim
        (consistent ((cantor_numeric_provable_iff .bottom).mp ⟨number, accepted⟩))

theorem bit_cantor_provability_equiv (formula : Formula) :
    (∃ number, chkCantor number formula.cantorCode = true) ↔
      (∃ number, chk number formula.code = true) :=
  (cantor_numeric_provable_iff formula).trans
    (numeric_provable_iff formula).symm

#guard chkCantor
  (Proof.fromAxiom (.equalityReflexive .zero)).cantorCode
  (Formula.equal .zero .zero).cantorCode == true

#print axioms cantorTreeOf_code
#print axioms cantorTreeCode_of
#print axioms cantor_numeric_provable_iff
#print axioms bit_cantor_provability_equiv

end Kafes.Aritmetik
