import Aritmetik.KosegenGecerliKopru
import AritmetikLob.GenelLob
import AritmetikLob.SecilmisHBL

namespace Kafes.Aritmetik

theorem lobPairNumeral_provable (code : Nat) :
    Provable (.equal (cantorPairTerm .zero (compactNumeral code))
      (compactNumeral (lobTheoremCode code))) := by
  have inputs : TermwiseProvableEq
      [Term.zero, compactNumeral code] [numeral 0, numeral code] :=
    .cons (provable_axiom (.equalityReflexive .zero))
      (.cons (compactNumeral_provable code) .nil)
  have converted : Provable (.equal
      (cantorPairTerm .zero (compactNumeral code))
      (cantorPairTerm (numeral 0) (numeral code))) := by
    simpa [cantorPairTerm, TermArgs.fromList] using
      (provable_call_congr cantorPairCode inputs [])
  have numeric : Provable (.equal
      (cantorPairTerm (numeral 0) (numeral code))
      (numeral (lobTheoremCode code))) := by
    have calculated := PRCode.provable_numeric cantorPairCode
      cantorPairCode_wellFormed [0, code] (by rfl)
    simpa [cantorPairTerm, TermArgs.numerals, TermArgs.fromList,
      cantorPairCode_eval, lobTheoremCode] using calculated
  exact provable_eq_trans (provable_eq_trans converted numeric)
    (provable_eq_symm (compactNumeral_provable (lobTheoremCode code)))

def lobReflectionTemplate (function : PRCode) (target : Formula) : Formula :=
  .implies
    (Formula.exists (.equal
      (.call function (.cons (.bound 0)
        (.cons (compactNumeral function.code) .nil)))
      (.successor (cantorPairTerm .zero (.bound 1)))))
    target

theorem lobReflectionTemplate_oneParameter (function : PRCode)
    (target : Formula) (closed : target.Closed) :
    (lobReflectionTemplate function target).OneParameter := by
  intro first second same
  simp [lobReflectionTemplate, Formula.exists, Formula.negate,
    Formula.substitute, Term.substitute, TermArgs.substitute,
    cantorPairTerm, underBinder, compactNumeral_substitute,
    closed first, closed second, same]

theorem lobReflectionTemplate_instantiate (function : PRCode)
    (target : Formula) (closed : target.Closed) (number : Nat) :
    (lobReflectionTemplate function target).instantiate
      (compactNumeral number) =
      .implies
        (Formula.exists (.equal
          (.call function (.cons (.bound 0)
            (.cons (compactNumeral function.code) .nil)))
          (.successor (cantorPairTerm .zero (compactNumeral number)))))
        target := by
  simp [lobReflectionTemplate, Formula.instantiate, Formula.exists,
    Formula.negate, Formula.substitute, Term.substitute,
    TermArgs.substitute, cantorPairTerm, underBinder, atZero,
    Term.shift, compactNumeral_substitute,
    closed (atZero (compactNumeral number))]

def lobDynamicBox (function : PRCode) (formulaCode : Nat) : Formula :=
  Formula.exists (.equal
    (.call function (.cons (.bound 0)
      (.cons (compactNumeral function.code) .nil)))
    (.successor (cantorPairTerm .zero (compactNumeral formulaCode))))

theorem lobDynamicBox_equivalence (function : PRCode) (formula : Formula) :
    Provable (.implies (lobDynamicBox function formula.code)
      (lobBoxBy function formula)) ∧
    Provable (.implies (lobBoxBy function formula)
      (lobDynamicBox function formula.code)) := by
  let body : Formula := Formula.exists (.equal
    (.call function (.cons (.bound 0)
      (.cons (compactNumeral function.code) .nil)))
    (.successor (.bound 1)))
  have dynamicShape : body.instantiate
      (cantorPairTerm .zero (compactNumeral formula.code)) =
      lobDynamicBox function formula.code := by
    simp [body, lobDynamicBox, Formula.instantiate, Formula.exists,
      Formula.negate, Formula.substitute, Term.substitute,
      TermArgs.substitute, cantorPairTerm, underBinder, atZero,
      Term.shift, compactNumeral_substitute]
  have fixedShape : body.instantiate
      (compactNumeral (lobTheoremCode formula.code)) =
      lobBoxBy function formula := by
    simp [body, lobBoxBy, Formula.instantiate, Formula.exists,
      Formula.negate, Formula.substitute, Term.substitute,
      TermArgs.substitute, underBinder, atZero,
      Term.shift, compactNumeral_substitute]
  constructor
  · have forward := provable_mp
      (provable_axiom (.equalitySubstitution body
        (cantorPairTerm .zero (compactNumeral formula.code))
        (compactNumeral (lobTheoremCode formula.code))))
      (lobPairNumeral_provable formula.code)
    simpa only [dynamicShape, fixedShape] using forward
  · have backward := provable_mp
      (provable_axiom (.equalitySubstitution body
        (compactNumeral (lobTheoremCode formula.code))
        (cantorPairTerm .zero (compactNumeral formula.code))))
      (provable_eq_symm (lobPairNumeral_provable formula.code))
    simpa only [dynamicShape, fixedShape] using backward

theorem lobBoxBy_diagonal (function : PRCode) :
    HasBoxDiagonal (lobBoxBy function) := by
  intro target closed
  let body := lobReflectionTemplate function target
  obtain ⟨substitution, _, _, forward, backward⟩ :=
    fixedPoint_internal_uniform body
      (lobReflectionTemplate_oneParameter function target closed)
  let diagonal := fixedPoint substitution body
  have shape : body.instantiate (compactNumeral diagonal.code) =
      .implies (lobDynamicBox function diagonal.code) target := by
    simpa only [body, lobDynamicBox] using
      (lobReflectionTemplate_instantiate function target closed diagonal.code)
  obtain ⟨dynamicToBox, boxToDynamic⟩ :=
    lobDynamicBox_equivalence function diagonal
  refine ⟨diagonal, ?_, ?_⟩
  · have mapped : Provable (.implies
        (.implies (lobDynamicBox function diagonal.code) target)
        (.implies (lobBoxBy function diagonal) target)) :=
      provable_precompose target boxToDynamic
    have original : Provable (.implies diagonal
        (.implies (lobDynamicBox function diagonal.code) target)) := by
      rw [← shape]
      exact forward
    exact provable_compose original mapped
  · have mapped : Provable (.implies
        (.implies (lobBoxBy function diagonal) target)
        (.implies (lobDynamicBox function diagonal.code) target)) :=
      provable_precompose target dynamicToBox
    have original : Provable (.implies
        (.implies (lobDynamicBox function diagonal.code) target) diagonal) := by
      rw [← shape]
      exact backward
    exact provable_compose mapped original

end Kafes.Aritmetik
