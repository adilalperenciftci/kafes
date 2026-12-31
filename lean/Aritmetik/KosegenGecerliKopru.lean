import Aritmetik.KosegenUniformPR
import Aritmetik.LobKosegenBag

namespace Kafes.Aritmetik

theorem fixedPoint_internal_of_valid_syntaxDepthCorrect
    (correct : ∀ formula : Formula,
      syntaxDepthOutput formula.code = substitutedCode formula.code)
    (body : Formula) (onlyParameter : body.OneParameter) :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      (Provable (.implies (fixedPoint function body)
        (body.instantiate
          (compactNumeral (fixedPoint function body).code))) ∧
       Provable (.implies
        (body.instantiate
          (compactNumeral (fixedPoint function body).code))
        (fixedPoint function body))) := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ := syntaxDepthOutput_code
  refine ⟨function, wellFormed, unary,
    fixedPoint_internal_local function wellFormed unary body onlyParameter ?_⟩
  exact (evaluates (diagonalTemplate function body).code).trans
    (correct (diagonalTemplate function body))

theorem fixedPoint_internal_uniform (body : Formula)
    (onlyParameter : body.OneParameter) :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      (Provable (.implies (fixedPoint function body)
        (body.instantiate
          (compactNumeral (fixedPoint function body).code))) ∧
       Provable (.implies
        (body.instantiate
          (compactNumeral (fixedPoint function body).code))
        (fixedPoint function body))) := by
  obtain ⟨function, wellFormed, unary, represents⟩ := substitutedCode_code
  exact ⟨function, wellFormed, unary,
    fixedPoint_internal function wellFormed unary represents body onlyParameter⟩

theorem arithmeticDiagonal (checker : PRCode) :
    HasArithmeticDiagonal checker := by
  obtain ⟨function, wellFormed, unary, represents⟩ := substitutedCode_code
  exact arithmeticDiagonal_if_substitution_program checker function
    wellFormed unary represents

theorem reflection_iff_if_checker_hbl (checker : PRCode)
    (necessitation : ∀ {formula : Formula}, Provable formula →
      Provable (boxedBy checker formula))
    (distribution : ∀ premise conclusion : Formula,
      Provable (.implies (boxedBy checker (.implies premise conclusion))
        (.implies (boxedBy checker premise) (boxedBy checker conclusion))))
    (internalization : ∀ formula : Formula,
      Provable (.implies (boxedBy checker formula)
        (boxedBy checker (boxedBy checker formula))))
    (formula : Formula) (closed : formula.Closed) :
    Provable (.implies (boxedBy checker formula) formula) ↔
      Provable formula :=
  reflection_iff_if_internal_hbl checker necessitation distribution
    internalization (arithmeticDiagonal checker) formula closed

theorem own_consistency_if_checker_hbl (checker : PRCode)
    (checkerWellFormed : checker.WellFormed)
    (checkerBinary : checker.arity = 2)
    (checkerRepresents : checkerRepresentation checker)
    (distribution : ∀ premise conclusion : Formula,
      Provable (.implies (boxedBy checker (.implies premise conclusion))
        (.implies (boxedBy checker premise) (boxedBy checker conclusion))))
    (internalization : ∀ formula : Formula,
      Provable (.implies (boxedBy checker formula)
        (boxedBy checker (boxedBy checker formula)))) :
    (Formula.implies (boxedBy checker Formula.bottom)
      Formula.bottom).TrueInStandard ∧
    ¬Provable (.implies (boxedBy checker Formula.bottom)
      Formula.bottom) := by
  constructor
  · exact consistency_true_if_represents checker checkerRepresents
  · apply consistency_unprovable_if_internal_hbl checker
      (fun {formula} proven => boxedBy_hbl1_if_represents checker
        checkerWellFormed checkerBinary checkerRepresents proven)
      distribution internalization
    exact arithmeticDiagonal checker

#print axioms fixedPoint_internal_of_valid_syntaxDepthCorrect
#print axioms fixedPoint_internal_uniform
#print axioms arithmeticDiagonal
#print axioms reflection_iff_if_checker_hbl
#print axioms own_consistency_if_checker_hbl

end Kafes.Aritmetik
