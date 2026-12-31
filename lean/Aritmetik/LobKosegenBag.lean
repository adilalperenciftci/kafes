import Aritmetik.LobKosullu
import Aritmetik.KosegenIc

namespace Kafes.Aritmetik

def reflectionTemplate (checker : PRCode) (target : Formula) : Formula :=
  .implies
    (Formula.exists (.equal
      (.call checker (.cons (.bound 0) (.cons (.bound 1) .nil)))
      (.successor .zero)))
    target

theorem reflectionTemplate_oneParameter (checker : PRCode)
    (target : Formula) (closed : target.Closed) :
    (reflectionTemplate checker target).OneParameter := by
  intro first second same
  simp [reflectionTemplate, Formula.exists, Formula.negate,
    Formula.substitute, Term.substitute, TermArgs.substitute,
    underBinder, closed first, closed second, same]

theorem reflectionTemplate_instantiate (checker : PRCode)
    (target : Formula) (closed : target.Closed) (number : Nat) :
    (reflectionTemplate checker target).instantiate (compactNumeral number) =
      .implies
        (Formula.exists (.equal
          (.call checker (.cons (.bound 0)
            (.cons (compactNumeral number) .nil)))
          (.successor .zero))) target := by
  simp [reflectionTemplate, Formula.instantiate, Formula.exists,
    Formula.negate, Formula.substitute, Term.substitute,
    TermArgs.substitute, underBinder, atZero, Term.shift,
    compactNumeral_substitute,
    closed (atZero (compactNumeral number))]

theorem arithmeticDiagonal_if_substitution_program (checker function : PRCode)
    (wellFormed : function.WellFormed) (unary : function.arity = 1)
    (represents : ∀ number, function.eval [number] = substitutedCode number) :
    HasArithmeticDiagonal checker := by
  intro target closed
  let body := reflectionTemplate checker target
  let diagonal := fixedPoint function body
  have single : body.OneParameter :=
    reflectionTemplate_oneParameter checker target closed
  obtain ⟨forward, backward⟩ :=
    fixedPoint_internal function wellFormed unary represents body single
  have shape : body.instantiate (compactNumeral diagonal.code) =
      .implies (boxedBy checker diagonal) target := by
    simpa only [body, diagonal, boxedBy] using
      (reflectionTemplate_instantiate checker target closed diagonal.code)
  refine ⟨diagonal, ?_, ?_⟩
  · rw [← shape]
    exact forward
  · rw [← shape]
    exact backward

theorem own_consistency_if_uniform_hbl (checker substitution : PRCode)
    (checkerWellFormed : checker.WellFormed)
    (checkerBinary : checker.arity = 2)
    (checkerRepresents : checkerRepresentation checker)
    (substitutionWellFormed : substitution.WellFormed)
    (substitutionUnary : substitution.arity = 1)
    (substitutionRepresents : ∀ number,
      substitution.eval [number] = substitutedCode number)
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
    exact arithmeticDiagonal_if_substitution_program checker substitution
      substitutionWellFormed substitutionUnary substitutionRepresents

#print axioms reflectionTemplate_oneParameter
#print axioms reflectionTemplate_instantiate
#print axioms arithmeticDiagonal_if_substitution_program
#print axioms own_consistency_if_uniform_hbl

end Kafes.Aritmetik
