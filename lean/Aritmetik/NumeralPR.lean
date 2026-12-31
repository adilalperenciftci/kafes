import Aritmetik.CantorKod

namespace Kafes.Aritmetik

def Term.cantorCode (term : Term) : Nat := cantorEncode term

def cantorTermSuccessorCode (inner : Nat) : Nat :=
  2 * cantorPair 2 inner + 1

def cantorNumeralCode (number : Nat) : Nat :=
  number.rec 0 (fun _ previous => cantorTermSuccessorCode previous)

#guard cantorNumeralCode 0 == (numeral 0).cantorCode
#guard cantorNumeralCode 3 == (numeral 3).cantorCode

theorem cantorTermSuccessorCode_correct (term : Term) :
    cantorTermSuccessorCode term.cantorCode =
      (Term.successor term).cantorCode := rfl

theorem cantorNumeralCode_correct (number : Nat) :
    cantorNumeralCode number = (numeral number).cantorCode := by
  induction number with
  | zero => rfl
  | succ number hypothesis =>
      change cantorTermSuccessorCode (cantorNumeralCode number) =
        (Term.successor (numeral number)).cantorCode
      rw [hypothesis, cantorTermSuccessorCode_correct]

theorem cantorTermSuccessorCode_primrec :
    Primrec cantorTermSuccessorCode := by
  have paired : Primrec (fun inner : Nat => cantorPair 2 inner) :=
    cantorPair_primrec.comp (Primrec.const 2) Primrec.id
  have doubled : Primrec (fun inner : Nat => 2 * cantorPair 2 inner) :=
    Primrec.nat_mul.comp (Primrec.const 2) paired
  exact (Primrec.succ.comp doubled).of_eq (fun _ => rfl)

theorem cantorNumeralCode_primrec : Primrec cantorNumeralCode := by
  have step : Primrec₂ (fun (_ : Nat) (previous : Nat) =>
      cantorTermSuccessorCode previous) :=
    cantorTermSuccessorCode_primrec.comp₂ Primrec₂.right
  exact (Primrec.nat_rec₁ 0 step).of_eq (fun _ => rfl)

theorem cantorNumeral_primrec :
    Primrec (fun number : Nat => (numeral number).cantorCode) :=
  cantorNumeralCode_primrec.of_eq cantorNumeralCode_correct

#print axioms cantorNumeralCode_correct
#print axioms cantorNumeral_primrec

end Kafes.Aritmetik
