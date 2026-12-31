import Aritmetik.Denetci
import Aritmetik.Numeral
import Aritmetik.Niceleyici

namespace Kafes.Aritmetik

def checkerRepresentation (function : PRCode) : Prop :=
  ∀ proofCode formulaCode,
    function.eval [proofCode, formulaCode] = (chk proofCode formulaCode).toNat

def boxedBy (function : PRCode) (formula : Formula) : Formula :=
  Formula.exists (.equal
    (.call function
      (.cons (.bound 0) (.cons (compactNumeral formula.code) .nil)))
    (.successor .zero))

theorem boxedBy_closed (function : PRCode) (formula : Formula) :
    (boxedBy function formula).Closed := by
  intro replacement
  simp [boxedBy, Formula.exists, Formula.negate, Formula.substitute,
    Term.substitute, TermArgs.substitute, underBinder,
    compactNumeral_substitute]

theorem Formula.trueIn_exists (body : Formula) (environment : Nat → Nat) :
    (Formula.exists body).TrueIn environment ↔
      ∃ value : Nat, body.TrueIn (bind environment value) := by
  change (¬∀ value : Nat, ¬body.TrueIn (bind environment value)) ↔
    ∃ value : Nat, body.TrueIn (bind environment value)
  constructor
  · intro refuted
    apply Classical.byContradiction
    intro noWitness
    apply refuted
    intro value given
    exact noWitness ⟨value, given⟩
  · rintro ⟨value, given⟩ allRefutations
    exact allRefutations value given

theorem boxedBy_truth (function : PRCode) (formula : Formula)
    (environment : Nat → Nat) :
    (boxedBy function formula).TrueIn environment ↔
      ∃ proofCode, function.eval [proofCode, formula.code] = 1 := by
  rw [boxedBy, Formula.trueIn_exists]
  simp only [Formula.TrueIn, Term.value, TermArgs.value, bind,
    compactNumeral_value]

theorem boxedBy_numeric_iff (function : PRCode) (formula : Formula)
    (represents : checkerRepresentation function) (environment : Nat → Nat) :
    (boxedBy function formula).TrueIn environment ↔
      ∃ proofCode, chk proofCode formula.code = true := by
  rw [boxedBy_truth]
  constructor
  · rintro ⟨proofCode, accepted⟩
    refine ⟨proofCode, ?_⟩
    rw [represents proofCode formula.code] at accepted
    cases checked : chk proofCode formula.code with
    | false => simp [checked] at accepted
    | true => rfl
  · rintro ⟨proofCode, accepted⟩
    refine ⟨proofCode, ?_⟩
    rw [represents proofCode formula.code, accepted]
    rfl

theorem boxedBy_sound (function : PRCode) (formula : Formula)
    (represents : checkerRepresentation function) :
    (boxedBy function formula).TrueInStandard ↔ Provable formula := by
  constructor
  · intro statement
    exact (numeric_provable_iff formula).mp
      ((boxedBy_numeric_iff function formula represents (fun _ => 0)).mp
        (statement (fun _ => 0)))
  · intro given environment
    exact (boxedBy_numeric_iff function formula represents environment).mpr
      ((numeric_provable_iff formula).mpr given)

#print axioms boxedBy_truth
#print axioms boxedBy_sound
#print axioms boxedBy_closed

end Kafes.Aritmetik
