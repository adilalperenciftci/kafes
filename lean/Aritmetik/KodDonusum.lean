import Aritmetik.CantorKatla
import Aritmetik.AgacIlkel

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

def bitLeafCode (value : Nat) : Nat := 2 * value

def bitNodeCode (first second : Nat) : Nat :=
  2 * Kafes.Sayi.pair first second + 1

def cantorToBitCode (number : Nat) : Nat :=
  cantorFoldNumeric bitLeafCode bitNodeCode number

theorem bitTreeFold (tree : Tree) :
    cantorTreeFold bitLeafCode bitNodeCode tree = tree.code := by
  induction tree with
  | leaf value => rfl
  | node first second firstHypothesis secondHypothesis =>
      simp [cantorTreeFold, bitNodeCode, Tree.code,
        firstHypothesis, secondHypothesis]

theorem cantorToBitCode_correct (number : Nat) :
    cantorToBitCode number = (cantorTreeOf number).code := by
  exact (cantorFoldNumeric_correct bitLeafCode bitNodeCode number).trans
    (bitTreeFold (cantorTreeOf number))

theorem bitLeafCode_primrec : Primrec bitLeafCode :=
  (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq (fun _ => rfl)

theorem bitNodeCode_primrec : Primrec₂ bitNodeCode := by
  have doubled : Primrec₂ (fun first second : Nat =>
      2 * Kafes.Sayi.pair first second) :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 2) sayi_pair_primrec
  exact (Primrec.succ.comp₂ doubled).of_eq (fun _ _ => rfl)

theorem cantorToBitCode_primrec : Primrec cantorToBitCode :=
  cantorFoldNumeric_primrec bitLeafCode bitNodeCode
    bitLeafCode_primrec bitNodeCode_primrec

theorem cantorToBitCode_of_tree (tree : Tree) :
    cantorToBitCode (cantorTreeCode tree) = tree.code := by
  rw [cantorToBitCode_correct, cantorTreeOf_code]

theorem cantorToBitCode_of_formula (formula : Formula) :
    cantorToBitCode formula.cantorCode = formula.code :=
  cantorToBitCode_of_tree (Kafes.Sayi.Coded.toTree formula)

theorem cantorToBitCode_of_proof (proof : Proof) :
    cantorToBitCode proof.cantorCode = proof.code :=
  cantorToBitCode_of_tree (Kafes.Sayi.Coded.toTree proof)

#print axioms cantorToBitCode_correct
#print axioms cantorToBitCode_primrec
#print axioms cantorToBitCode_of_formula
#print axioms cantorToBitCode_of_proof

end Kafes.Aritmetik
