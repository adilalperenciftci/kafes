import Aritmetik.CantorAralik

namespace Kafes.Aritmetik

def lobTriangleRemainderTerm (index : Term) : Term :=
  natSubTerm (triangularTerm index) index

theorem lobTriangleRemainder_zero :
    Provable (.equal (lobTriangleRemainderTerm .zero) .zero) := by
  have changed : Provable (.equal
      (natSubTerm (triangularTerm .zero) .zero)
      (natSubTerm .zero .zero)) := by
    simpa [natSubTerm, TermArgs.fromList] using
      (provable_call_replace natSubCode [] [.zero] triangularCode_zero)
  exact provable_eq_trans changed (natSubTerm_zero .zero)

theorem lobTriangleRemainder_successor (index : Term) :
    Provable (.equal (lobTriangleRemainderTerm (.successor index))
      (triangularTerm index)) := by
  have triangle : Provable (.equal (triangularTerm (.successor index))
      (.add (.successor index) (triangularTerm index))) :=
    provable_eq_trans (triangularTerm_successor_add index)
      (additionCommutative_terms (triangularTerm index) (.successor index))
  have changed : Provable (.equal
      (natSubTerm (triangularTerm (.successor index)) (.successor index))
      (natSubTerm (.add (.successor index) (triangularTerm index))
        (.successor index))) := by
    simpa [natSubTerm, TermArgs.fromList] using
      (provable_call_replace natSubCode [] [(.successor index)] triangle)
  exact provable_eq_trans changed
    (natSubTerm_add_left (.successor index) (triangularTerm index))

theorem lobTriangleLower_zero :
    Provable (.equal (triangularTerm .zero)
      (.add .zero (lobTriangleRemainderTerm .zero))) := by
  have simplified : Provable (.equal
      (.add .zero (lobTriangleRemainderTerm .zero)) .zero) :=
    provable_eq_trans
      (provable_add_second .zero (lobTriangleRemainderTerm .zero) .zero
        lobTriangleRemainder_zero)
      (provable_axiom (.additionZero .zero))
  exact provable_eq_trans triangularCode_zero (provable_eq_symm simplified)

theorem lobTriangleLower_successor (index : Term) :
    Provable (.equal (triangularTerm (.successor index))
      (.add (.successor index)
        (lobTriangleRemainderTerm (.successor index)))) := by
  have triangle : Provable (.equal (triangularTerm (.successor index))
      (.add (.successor index) (triangularTerm index))) :=
    provable_eq_trans (triangularTerm_successor_add index)
      (additionCommutative_terms (triangularTerm index) (.successor index))
  exact provable_eq_trans triangle
    (provable_add_second (.successor index) (triangularTerm index)
      (lobTriangleRemainderTerm (.successor index))
      (provable_eq_symm (lobTriangleRemainder_successor index)))

def lobTriangleLowerBody : Formula :=
  .equal (triangularTerm (.bound 0))
    (.add (.bound 0) (lobTriangleRemainderTerm (.bound 0)))

theorem lobTriangleLower_base :
    Provable (lobTriangleLowerBody.instantiate .zero) := by
  simpa [lobTriangleLowerBody, Formula.instantiate, Formula.substitute,
    Term.substitute, TermArgs.substitute, atZero, triangularTerm,
    lobTriangleRemainderTerm, natSubTerm] using lobTriangleLower_zero

theorem lobTriangleLower_step :
    Provable (.implies lobTriangleLowerBody
      (lobTriangleLowerBody.substitute atSuccessor)) := by
  have step : Provable (.equal (triangularTerm (.successor (.bound 0)))
      (.add (.successor (.bound 0))
        (lobTriangleRemainderTerm (.successor (.bound 0))))) :=
    lobTriangleLower_successor (.bound 0)
  simpa [lobTriangleLowerBody, Formula.substitute, Term.substitute,
    TermArgs.substitute, atSuccessor, triangularTerm,
    lobTriangleRemainderTerm, natSubTerm] using
    (provable_weaken_under (premise := lobTriangleLowerBody) step)

theorem lobTriangleLower_universal :
    Provable (.universal lobTriangleLowerBody) :=
  provable_mp
    (provable_mp (provable_axiom (.induction lobTriangleLowerBody))
      lobTriangleLower_base)
    (provable_universal lobTriangleLower_step)

theorem lobTriangleLower_terms (index : Term) :
    Provable (.equal (triangularTerm index)
      (.add index (lobTriangleRemainderTerm index))) := by
  simpa [lobTriangleLowerBody, Formula.instantiate, Formula.substitute,
    Term.substitute, TermArgs.substitute, atZero, triangularTerm,
    lobTriangleRemainderTerm, natSubTerm, Term.shift_instantiate] using
    (provable_universal_instantiate lobTriangleLowerBody index
      lobTriangleLower_universal)

def lobPairFirstGap (first second : Term) : Term :=
  .add second
    (.add (lobTriangleRemainderTerm (.add first second)) second)

theorem lobPairTerm_from_first (first second : Term) :
    Provable (.equal (cantorPairTerm first second)
      (.add first (lobPairFirstGap first second))) := by
  let total : Term := .add first second
  let remainder : Term := lobTriangleRemainderTerm total
  have triangle : Provable (.equal (triangularTerm total)
      (.add total remainder)) := lobTriangleLower_terms total
  have converted : Provable (.equal
      (.add (triangularTerm total) second)
      (.add (.add total remainder) second)) :=
    provable_add_first (triangularTerm total) second (.add total remainder)
      triangle
  have associated : Provable (.equal
      (.add (.add total remainder) second)
      (.add first (.add second (.add remainder second)))) := by
    exact provable_eq_trans
      (additionAssociative_terms total remainder second)
      (additionAssociative_terms first second (.add remainder second))
  exact provable_eq_trans (cantorPairCode_terms first second)
    (provable_eq_trans converted
      (by simpa [total, remainder, lobPairFirstGap] using associated))

theorem lobPairTerm_from_second (first second : Term) :
    Provable (.equal (cantorPairTerm first second)
      (.add second (triangularTerm (.add first second)))) :=
  provable_eq_trans (cantorPairCode_terms first second)
    (additionCommutative_terms (triangularTerm (.add first second)) second)

def lobPairRightGap (ruleIndex inner : Term) : Term :=
  .add ruleIndex
    (.add (lobTriangleRemainderTerm (.add (.successor ruleIndex) inner)) inner)

theorem lobPairTerm_positive_right (ruleIndex inner : Term) :
    Provable (.equal (cantorPairTerm (.successor ruleIndex) inner)
      (.add (.successor inner) (lobPairRightGap ruleIndex inner))) := by
  let total : Term := .add (.successor ruleIndex) inner
  let remainder : Term := lobTriangleRemainderTerm total
  let tail : Term := .add remainder inner
  have triangle : Provable (.equal (triangularTerm total)
      (.add total remainder)) := lobTriangleLower_terms total
  have converted : Provable (.equal
      (.add (triangularTerm total) inner)
      (.add (.add total remainder) inner)) :=
    provable_add_first (triangularTerm total) inner (.add total remainder)
      triangle
  have associated : Provable (.equal
      (.add (.add total remainder) inner) (.add total tail)) :=
    additionAssociative_terms total remainder inner
  have swapped : Provable (.equal (.add total tail)
      (.add (.add inner (.successor ruleIndex)) tail)) :=
    provable_add_first total tail (.add inner (.successor ruleIndex))
      (additionCommutative_terms (.successor ruleIndex) inner)
  have regrouped : Provable (.equal
      (.add (.add inner (.successor ruleIndex)) tail)
      (.add inner (.add (.successor ruleIndex) tail))) :=
    additionAssociative_terms inner (.successor ruleIndex) tail
  have changed : Provable (.equal
      (.add inner (.add (.successor ruleIndex) tail))
      (.add inner (.successor (.add ruleIndex tail)))) :=
    provable_add_second inner (.add (.successor ruleIndex) tail)
      (.successor (.add ruleIndex tail))
      (additionSuccessorLeft_terms ruleIndex tail)
  have successor : Provable (.equal
      (.add inner (.successor (.add ruleIndex tail)))
      (.successor (.add inner (.add ruleIndex tail)))) :=
    provable_axiom (.additionSuccessor inner (.add ruleIndex tail))
  have completed : Provable (.equal
      (.successor (.add inner (.add ruleIndex tail)))
      (.add (.successor inner) (.add ruleIndex tail))) :=
    provable_eq_symm (additionSuccessorLeft_terms inner (.add ruleIndex tail))
  have chain := provable_eq_trans (cantorPairCode_terms (.successor ruleIndex) inner)
    (provable_eq_trans converted (provable_eq_trans associated
      (provable_eq_trans swapped (provable_eq_trans regrouped
        (provable_eq_trans changed (provable_eq_trans successor completed))))))
  simpa only [total, remainder, tail, lobPairRightGap] using chain

theorem lobPairTerm_child_gap (ruleIndex inner child gap : Term)
    (innerShape : Provable (.equal inner (.add child gap))) :
    Provable (.equal (cantorPairTerm (.successor ruleIndex) inner)
      (.add (.successor child) (.add gap (lobPairRightGap ruleIndex inner)))) := by
  have next : Provable (.equal (.successor inner)
      (.add (.successor child) gap)) :=
    provable_eq_trans (provable_eq_successor innerShape)
      (provable_eq_symm (additionSuccessorLeft_terms child gap))
  have changed : Provable (.equal
      (.add (.successor inner) (lobPairRightGap ruleIndex inner))
      (.add (.add (.successor child) gap)
        (lobPairRightGap ruleIndex inner))) :=
    provable_add_first (.successor inner) (lobPairRightGap ruleIndex inner)
      (.add (.successor child) gap) next
  exact provable_eq_trans (lobPairTerm_positive_right ruleIndex inner)
    (provable_eq_trans changed
      (additionAssociative_terms (.successor child) gap
        (lobPairRightGap ruleIndex inner)))

def lobNodeTerm (ruleIndex firstChild secondChild : Term) : Term :=
  cantorPairTerm (.successor ruleIndex)
    (cantorPairTerm firstChild secondChild)

theorem lobNode_first_gap (ruleIndex firstChild secondChild : Term) :
    Provable (.equal (lobNodeTerm ruleIndex firstChild secondChild)
      (.add (.successor firstChild)
        (.add (lobPairFirstGap firstChild secondChild)
          (lobPairRightGap ruleIndex
            (cantorPairTerm firstChild secondChild))))) :=
  lobPairTerm_child_gap ruleIndex (cantorPairTerm firstChild secondChild)
    firstChild (lobPairFirstGap firstChild secondChild)
    (lobPairTerm_from_first firstChild secondChild)

theorem lobNode_second_gap (ruleIndex firstChild secondChild : Term) :
    Provable (.equal (lobNodeTerm ruleIndex firstChild secondChild)
      (.add (.successor secondChild)
        (.add (triangularTerm (.add firstChild secondChild))
          (lobPairRightGap ruleIndex
            (cantorPairTerm firstChild secondChild))))) :=
  lobPairTerm_child_gap ruleIndex (cantorPairTerm firstChild secondChild)
    secondChild (triangularTerm (.add firstChild secondChild))
    (lobPairTerm_from_second firstChild secondChild)

def lobNodeNumber (ruleIndex firstChild secondChild : Nat) : Nat :=
  cantorPair (ruleIndex + 1) (cantorPair firstChild secondChild)

theorem lobNode_children_lt (ruleIndex firstChild secondChild : Nat) :
    firstChild < lobNodeNumber ruleIndex firstChild secondChild ∧
    secondChild < lobNodeNumber ruleIndex firstChild secondChild := by
  have leftBound : firstChild ≤ cantorPair firstChild secondChild := by
    have lower := triangular_lower (firstChild + secondChild)
    unfold cantorPair
    omega
  have rightBound : secondChild ≤ cantorPair firstChild secondChild := by
    unfold cantorPair
    omega
  have outerBound := triangular_lower
    ((ruleIndex + 1) + cantorPair firstChild secondChild)
  change firstChild <
      triangular ((ruleIndex + 1) + cantorPair firstChild secondChild) +
        cantorPair firstChild secondChild ∧
    secondChild <
      triangular ((ruleIndex + 1) + cantorPair firstChild secondChild) +
        cantorPair firstChild secondChild
  constructor <;> omega

end Kafes.Aritmetik
