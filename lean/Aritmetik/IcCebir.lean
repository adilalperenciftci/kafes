import Aritmetik.PRGenel
import Aritmetik.PRHesap

namespace Kafes.Aritmetik

theorem provable_eq_context_rule (context first second : Term) :
    Provable (.implies (.equal first second)
      (.equal (context.substitute (atZero first))
        (context.substitute (atZero second)))) := by
  let before := context.substitute (atZero first)
  let template : Formula := .equal before.shift context
  have substitution : Provable (.implies (.equal first second)
      (.implies (.equal before before)
        (.equal before (context.substitute (atZero second))))) := by
    simpa [template, before, AxiomCode.formula,
      Formula.instantiate, Formula.substitute, Term.substitute,
      Term.shift_instantiate] using
      (provable_axiom (.equalitySubstitution template first second))
  have reflexive : Provable (.implies (.equal first second)
      (.equal before before)) :=
    provable_mp (provable_axiom (.weaken _ (.equal first second)))
      (provable_axiom (.equalityReflexive before))
  exact provable_under reflexive substitution

theorem provable_eq_context_under (context first second : Term)
    {premise : Formula}
    (given : Provable (.implies premise (.equal first second))) :
    Provable (.implies premise
      (.equal (context.substitute (atZero first))
        (context.substitute (atZero second)))) :=
  provable_compose given (provable_eq_context_rule context first second)

def additionLeftZeroBody : Formula :=
  .equal (.add .zero (.bound 0)) (.bound 0)

theorem additionLeftZero_step :
    Provable (.implies additionLeftZeroBody
      (additionLeftZeroBody.substitute atSuccessor)) := by
  let counter : Term := .bound 0
  have recurrence : Provable (.equal
      (.add .zero (.successor counter))
      (.successor (.add .zero counter))) :=
    provable_axiom (.additionSuccessor .zero counter)
  have recurrenceUnder : Provable (.implies additionLeftZeroBody
      (.equal (.add .zero (.successor counter))
        (.successor (.add .zero counter)))) :=
    provable_mp (provable_axiom (.weaken _ additionLeftZeroBody)) recurrence
  have successorUnder : Provable (.implies additionLeftZeroBody
      (.equal (.successor (.add .zero counter))
        (.successor counter))) :=
    provable_eq_successor_rule (.add .zero counter) counter
  simpa [additionLeftZeroBody, Formula.substitute, Term.substitute,
    atSuccessor, counter] using
    (provable_eq_trans_under recurrenceUnder successorUnder)

theorem additionLeftZero_universal :
    Provable (.universal additionLeftZeroBody) := by
  have base : Provable (additionLeftZeroBody.instantiate .zero) := by
    simpa [AxiomCode.formula, additionLeftZeroBody,
      Formula.instantiate, Formula.substitute,
      Term.substitute, atZero] using
      (provable_axiom (.additionZero .zero))
  have step := provable_universal additionLeftZero_step
  exact provable_mp (provable_mp (provable_axiom
    (.induction additionLeftZeroBody)) base) step

theorem additionLeftZero_terms (term : Term) :
    Provable (.equal (.add .zero term) term) := by
  simpa [additionLeftZeroBody, Formula.instantiate, Formula.substitute,
    Term.substitute, atZero] using
    (provable_universal_instantiate additionLeftZeroBody term
      additionLeftZero_universal)

def additionSuccessorLeftBody : Formula :=
  .equal (.add (.successor (.bound 1)) (.bound 0))
    (.successor (.add (.bound 1) (.bound 0)))

theorem additionSuccessorLeft_step :
    Provable (.implies additionSuccessorLeftBody
      (additionSuccessorLeftBody.substitute atSuccessor)) := by
  let parameter : Term := .bound 1
  let counter : Term := .bound 0
  have left : Provable (.equal
      (.add (.successor parameter) (.successor counter))
      (.successor (.add (.successor parameter) counter))) :=
    provable_axiom (.additionSuccessor (.successor parameter) counter)
  have leftUnder : Provable (.implies additionSuccessorLeftBody
      (.equal (.add (.successor parameter) (.successor counter))
        (.successor (.add (.successor parameter) counter)))) :=
    provable_mp (provable_axiom (.weaken _ additionSuccessorLeftBody)) left
  have middleUnder : Provable (.implies additionSuccessorLeftBody
      (.equal (.successor (.add (.successor parameter) counter))
        (.successor (.successor (.add parameter counter))))) :=
    provable_eq_successor_rule
      (.add (.successor parameter) counter)
      (.successor (.add parameter counter))
  have right : Provable (.equal
      (.successor (.successor (.add parameter counter)))
      (.successor (.add parameter (.successor counter)))) :=
    provable_eq_symm (provable_eq_successor
      (provable_axiom (.additionSuccessor parameter counter)))
  have rightUnder : Provable (.implies additionSuccessorLeftBody
      (.equal (.successor (.successor (.add parameter counter)))
        (.successor (.add parameter (.successor counter))))) :=
    provable_mp (provable_axiom (.weaken _ additionSuccessorLeftBody)) right
  simpa [additionSuccessorLeftBody, Formula.substitute, Term.substitute,
    atSuccessor, parameter, counter] using
    (provable_eq_trans_under
      (provable_eq_trans_under leftUnder middleUnder) rightUnder)

theorem additionSuccessorLeft_universal :
    Provable (.universal (.universal additionSuccessorLeftBody)) := by
  have base : Provable (additionSuccessorLeftBody.instantiate .zero) := by
    have first : Provable (.equal
        (.add (.successor (.bound 0)) .zero)
        (.successor (.bound 0))) :=
      provable_axiom (.additionZero (.successor (.bound 0)))
    have second : Provable (.equal
        (.successor (.bound 0))
        (.successor (.add (.bound 0) .zero))) :=
      provable_eq_symm (provable_eq_successor
        (provable_axiom (.additionZero (.bound 0))))
    simpa [additionSuccessorLeftBody, Formula.instantiate,
      Formula.substitute, Term.substitute, atZero] using
      (provable_eq_trans first second)
  have step := provable_universal additionSuccessorLeft_step
  have result : Provable (.universal additionSuccessorLeftBody) :=
    provable_mp (provable_mp
      (provable_axiom (.induction additionSuccessorLeftBody)) base) step
  exact provable_universal result

theorem additionSuccessorLeft_terms (first second : Term) :
    Provable (.equal (.add (.successor first) second)
      (.successor (.add first second))) := by
  let innerBody := additionSuccessorLeftBody.substitute
    (underBinder (atZero first))
  have outer : Provable (.universal innerBody) :=
    provable_universal_instantiate
      (.universal additionSuccessorLeftBody) first
      additionSuccessorLeft_universal
  have inner := provable_universal_instantiate innerBody second outer
  simpa [additionSuccessorLeftBody, innerBody, Formula.instantiate,
    Formula.substitute, Term.substitute, TermArgs.substitute,
    Term.shift_instantiate, underBinder, atZero] using inner

def additionCommutativeBody : Formula :=
  .equal (.add (.bound 1) (.bound 0)) (.add (.bound 0) (.bound 1))

theorem additionCommutative_step :
    Provable (.implies additionCommutativeBody
      (additionCommutativeBody.substitute atSuccessor)) := by
  let first : Term := .bound 1
  let second : Term := .bound 0
  have left : Provable (.equal (.add first (.successor second))
      (.successor (.add first second))) :=
    provable_axiom (.additionSuccessor first second)
  have leftUnder : Provable (.implies additionCommutativeBody
      (.equal (.add first (.successor second))
        (.successor (.add first second)))) :=
    provable_mp (provable_axiom (.weaken _ additionCommutativeBody)) left
  have middleUnder : Provable (.implies additionCommutativeBody
      (.equal (.successor (.add first second))
        (.successor (.add second first)))) :=
    provable_eq_successor_rule (.add first second) (.add second first)
  have right : Provable (.equal (.successor (.add second first))
      (.add (.successor second) first)) :=
    provable_eq_symm (additionSuccessorLeft_terms second first)
  have rightUnder : Provable (.implies additionCommutativeBody
      (.equal (.successor (.add second first))
        (.add (.successor second) first))) :=
    provable_mp (provable_axiom (.weaken _ additionCommutativeBody)) right
  simpa [additionCommutativeBody, Formula.substitute,
    Term.substitute, atSuccessor, first, second] using
    (provable_eq_trans_under
      (provable_eq_trans_under leftUnder middleUnder) rightUnder)

theorem additionCommutative_universal :
    Provable (.universal (.universal additionCommutativeBody)) := by
  have base : Provable (additionCommutativeBody.instantiate .zero) := by
    have one : Provable (.equal (.add (.bound 0) .zero) (.bound 0)) :=
      provable_axiom (.additionZero (.bound 0))
    have two : Provable (.equal (.bound 0) (.add .zero (.bound 0))) :=
      provable_eq_symm (additionLeftZero_terms (.bound 0))
    simpa [additionCommutativeBody, Formula.instantiate,
      Formula.substitute, Term.substitute, atZero] using
      (provable_eq_trans one two)
  have step := provable_universal additionCommutative_step
  have result : Provable (.universal additionCommutativeBody) :=
    provable_mp (provable_mp
      (provable_axiom (.induction additionCommutativeBody)) base) step
  exact provable_universal result

theorem additionCommutative_terms (first second : Term) :
    Provable (.equal (.add first second) (.add second first)) := by
  let innerBody := additionCommutativeBody.substitute
    (underBinder (atZero first))
  have outer : Provable (.universal innerBody) :=
    provable_universal_instantiate
      (.universal additionCommutativeBody) first
      additionCommutative_universal
  have inner := provable_universal_instantiate innerBody second outer
  simpa [additionCommutativeBody, innerBody, Formula.instantiate,
    Formula.substitute, Term.substitute, TermArgs.substitute,
    Term.shift_instantiate, underBinder, atZero] using inner

theorem provable_add_second (first left right : Term)
    (given : Provable (.equal left right)) :
    Provable (.equal (.add first left) (.add first right)) := by
  simpa [Term.substitute, Term.shift_instantiate, atZero] using
    (provable_eq_context (.add first.shift (.bound 0)) left right given)

def additionAssociativeBody : Formula :=
  .equal (.add (.add (.bound 2) (.bound 1)) (.bound 0))
    (.add (.bound 2) (.add (.bound 1) (.bound 0)))

theorem additionAssociative_step :
    Provable (.implies additionAssociativeBody
      (additionAssociativeBody.substitute atSuccessor)) := by
  let first : Term := .bound 2
  let second : Term := .bound 1
  let counter : Term := .bound 0
  have left : Provable (.equal
      (.add (.add first second) (.successor counter))
      (.successor (.add (.add first second) counter))) :=
    provable_axiom (.additionSuccessor (.add first second) counter)
  have leftUnder : Provable (.implies additionAssociativeBody
      (.equal (.add (.add first second) (.successor counter))
        (.successor (.add (.add first second) counter)))) :=
    provable_mp (provable_axiom (.weaken _ additionAssociativeBody)) left
  have middleUnder : Provable (.implies additionAssociativeBody
      (.equal (.successor (.add (.add first second) counter))
        (.successor (.add first (.add second counter))))) :=
    provable_eq_successor_rule
      (.add (.add first second) counter)
      (.add first (.add second counter))
  have adjusted : Provable (.equal
      (.add first (.add second (.successor counter)))
      (.add first (.successor (.add second counter)))) :=
    provable_add_second first
      (.add second (.successor counter))
      (.successor (.add second counter))
      (provable_axiom (.additionSuccessor second counter))
  have converted : Provable (.equal
      (.add first (.add second (.successor counter)))
      (.successor (.add first (.add second counter)))) :=
    provable_eq_trans adjusted
      (provable_axiom (.additionSuccessor first (.add second counter)))
  have rightUnder : Provable (.implies additionAssociativeBody
      (.equal (.successor (.add first (.add second counter)))
        (.add first (.add second (.successor counter))))) :=
    provable_mp (provable_axiom (.weaken _ additionAssociativeBody))
      (provable_eq_symm converted)
  simpa [additionAssociativeBody, Formula.substitute,
    Term.substitute, atSuccessor, first, second, counter] using
    (provable_eq_trans_under
      (provable_eq_trans_under leftUnder middleUnder) rightUnder)

theorem additionAssociative_universal :
    Provable (.universal (.universal (.universal additionAssociativeBody))) := by
  have base : Provable (additionAssociativeBody.instantiate .zero) := by
    let first : Term := .bound 1
    let second : Term := .bound 0
    have left : Provable (.equal
        (.add (.add first second) .zero) (.add first second)) :=
      provable_axiom (.additionZero (.add first second))
    have right : Provable (.equal
        (.add first second) (.add first (.add second .zero))) :=
      provable_eq_symm (provable_add_second first
        (.add second .zero) second
        (provable_axiom (.additionZero second)))
    simpa [additionAssociativeBody, Formula.instantiate,
      Formula.substitute, Term.substitute, atZero, first, second] using
      (provable_eq_trans left right)
  have step := provable_universal additionAssociative_step
  have result : Provable (.universal additionAssociativeBody) :=
    provable_mp (provable_mp
      (provable_axiom (.induction additionAssociativeBody)) base) step
  exact provable_universal (provable_universal result)

#print axioms provable_eq_context_rule
#print axioms additionLeftZero_universal
#print axioms additionLeftZero_terms
#print axioms additionSuccessorLeft_universal
#print axioms additionSuccessorLeft_terms
#print axioms additionCommutative_universal
#print axioms additionCommutative_terms
#print axioms additionAssociative_universal

end Kafes.Aritmetik
