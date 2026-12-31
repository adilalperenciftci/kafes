import Aritmetik.PRHesap

namespace Kafes.Aritmetik

theorem fixedPoint_internal (function : PRCode)
    (wellFormed : function.WellFormed) (unary : function.arity = 1)
    (represents : ∀ number, function.eval [number] = substitutedCode number)
    (body : Formula) (onlyParameter : body.OneParameter) :
    Provable (.implies (fixedPoint function body)
      (body.instantiate (compactNumeral (fixedPoint function body).code))) ∧
    Provable (.implies
      (body.instantiate (compactNumeral (fixedPoint function body).code))
      (fixedPoint function body)) := by
  let input := (diagonalTemplate function body).code
  let sentence := fixedPoint function body
  let diagonalCall : Term :=
    .call function (.cons (compactNumeral input) .nil)
  have value : function.eval [input] = sentence.code := by
    change function.eval [input] = (fixedPoint function body).code
    rw [represents, substitutedCode_template]
  have computed : Provable (.equal
      (.call function (.cons (numeral input) .nil))
      (numeral sentence.code)) := by
    have numeric := PRCode.provable_numeric function wellFormed [input]
      (by simp only [List.length_cons, List.length_nil, unary])
    simpa only [TermArgs.numerals, List.map_cons, List.map_nil,
      TermArgs.fromList, value] using numeric
  have inputConverted : Provable (.equal diagonalCall
      (.call function (.cons (numeral input) .nil))) := by
    simpa only [diagonalCall, List.nil_append, TermArgs.fromList] using
      (provable_call_replace function [] [] (compactNumeral_provable input))
  have outputConverted : Provable (.equal (numeral sentence.code)
      (compactNumeral sentence.code)) :=
    provable_eq_symm (compactNumeral_provable sentence.code)
  have calculate : Provable (.equal diagonalCall
      (compactNumeral sentence.code)) :=
    provable_eq_trans (provable_eq_trans inputConverted computed)
      outputConverted
  have forward : Provable (.implies (body.instantiate diagonalCall)
      (body.instantiate (compactNumeral sentence.code))) :=
    provable_mp
      (provable_axiom (.equalitySubstitution body diagonalCall
        (compactNumeral sentence.code))) calculate
  have backward : Provable (.implies
      (body.instantiate (compactNumeral sentence.code))
      (body.instantiate diagonalCall)) :=
    provable_mp
      (provable_axiom (.equalitySubstitution body
        (compactNumeral sentence.code) diagonalCall))
      (provable_eq_symm calculate)
  have shape : sentence = body.instantiate diagonalCall :=
    fixedPoint_shape function body onlyParameter
  simpa only [← shape, sentence] using And.intro forward backward

#print axioms fixedPoint_internal

end Kafes.Aritmetik
