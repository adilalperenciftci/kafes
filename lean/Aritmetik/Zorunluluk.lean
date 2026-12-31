import Aritmetik.Kutu
import Aritmetik.PRHesap

namespace Kafes.Aritmetik

theorem boxedBy_numeric_witness (function : PRCode)
    (wellFormed : function.WellFormed) (binary : function.arity = 2)
    (formula : Formula) (proofCode : Nat)
    (accepted : function.eval [proofCode, formula.code] = 1) :
    Provable (boxedBy function formula) := by
  have numeric : Provable (.equal
      (.call function (.cons (numeral proofCode)
        (.cons (numeral formula.code) .nil))) (.successor .zero)) := by
    have calculated := PRCode.provable_numeric function wellFormed
      [proofCode, formula.code] (by simp [binary])
    rw [accepted] at calculated
    exact calculated
  have conversion : Provable (.equal
      (.call function (.cons (numeral proofCode)
        (.cons (compactNumeral formula.code) .nil)))
      (.call function (.cons (numeral proofCode)
        (.cons (numeral formula.code) .nil)))) := by
    simpa only [TermArgs.fromList, List.cons_append, List.nil_append] using
      (provable_call_replace function [numeral proofCode] []
        (compactNumeral_provable formula.code))
  have matrix : Provable (.equal
      (.call function (.cons (numeral proofCode)
        (.cons (compactNumeral formula.code) .nil))) (.successor .zero)) :=
    provable_eq_trans conversion numeric
  let body : Formula := .equal
    (.call function
      (.cons (.bound 0) (.cons (compactNumeral formula.code) .nil)))
    (.successor .zero)
  have instantiated : body.instantiate (numeral proofCode) =
      .equal (.call function (.cons (numeral proofCode)
        (.cons (compactNumeral formula.code) .nil))) (.successor .zero) := by
    simp [body, Formula.instantiate, Formula.substitute, Term.substitute,
      TermArgs.substitute, atZero, compactNumeral_substitute]
  change Provable (Formula.exists body)
  exact provable_exists_from body (numeral proofCode)
    (by simpa only [instantiated] using matrix)

theorem boxedBy_hbl1_if_represents (function : PRCode)
    (wellFormed : function.WellFormed) (binary : function.arity = 2)
    (represents : checkerRepresentation function) {formula : Formula}
    (given : Provable formula) : Provable (boxedBy function formula) := by
  obtain ⟨proof, concluded⟩ := given
  have accepted : function.eval [proof.code, formula.code] = 1 := by
    rw [represents proof.code formula.code, chk_code proof formula concluded]
    rfl
  exact boxedBy_numeric_witness function wellFormed binary formula proof.code accepted

#print axioms boxedBy_numeric_witness
#print axioms boxedBy_hbl1_if_represents

end Kafes.Aritmetik
