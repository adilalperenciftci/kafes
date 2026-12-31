import Aritmetik.PRToplama

namespace Kafes.Aritmetik

theorem provable_universal_instantiate (body : Formula) (term : Term)
    (given : Provable (.universal body)) :
    Provable (body.instantiate term) :=
  provable_mp (provable_axiom (.universalEliminate body term)) given

theorem recursiveAdd_terms (counter parameter : Term) :
    Provable (.equal (recursiveAddTerm counter parameter)
      (.add parameter counter)) := by
  let innerBody := recursiveAddBody.substitute
    (underBinder (atZero parameter))
  have outer : Provable (.universal innerBody) :=
    provable_universal_instantiate
      (.universal recursiveAddBody) parameter recursiveAdd_universal
  have inner := provable_universal_instantiate
    innerBody counter outer
  simpa [recursiveAddBody, recursiveAddTerm, Formula.instantiate,
    Formula.substitute, Term.substitute, TermArgs.substitute,
    Term.shift_instantiate, atZero, underBinder, innerBody] using inner

#print axioms recursiveAdd_terms

end Kafes.Aritmetik
