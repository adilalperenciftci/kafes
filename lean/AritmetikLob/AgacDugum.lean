import AritmetikLob.AgacTablo

namespace Kafes.Aritmetik

theorem lobNodeValue_of_step (stepCode ruleCode : PRCode)
    (ruleIndex firstChild secondChild parameter : Term)
    (stepEquation : Provable (.equal
      (lobStepTerm stepCode (lobNodeTerm ruleIndex firstChild secondChild)
        (lobHistoryTerm stepCode
          (lobNodeTerm ruleIndex firstChild secondChild) parameter) parameter)
      (.call ruleCode (.cons ruleIndex
        (.cons (lobLookupTerm firstChild
          (lobNodeTerm ruleIndex firstChild secondChild)
          (lobHistoryTerm stepCode
            (lobNodeTerm ruleIndex firstChild secondChild) parameter))
        (.cons (lobLookupTerm secondChild
          (lobNodeTerm ruleIndex firstChild secondChild)
          (lobHistoryTerm stepCode
            (lobNodeTerm ruleIndex firstChild secondChild) parameter))
        (.cons parameter .nil))))))) :
    Provable (.equal
      (.call (lobValueCode stepCode)
        (.cons (lobNodeTerm ruleIndex firstChild secondChild)
          (.cons parameter .nil)))
      (.call ruleCode (.cons ruleIndex
        (.cons (.call (lobValueCode stepCode)
          (.cons firstChild (.cons parameter .nil)))
        (.cons (.call (lobValueCode stepCode)
          (.cons secondChild (.cons parameter .nil)))
        (.cons parameter .nil)))))) := by
  let node := lobNodeTerm ruleIndex firstChild secondChild
  let state := lobHistoryTerm stepCode node parameter
  let firstValue := lobLookupTerm firstChild node state
  let secondValue := lobLookupTerm secondChild node state
  let firstGap : Term := .add (lobPairFirstGap firstChild secondChild)
    (lobPairRightGap ruleIndex (cantorPairTerm firstChild secondChild))
  let secondGap : Term := .add (triangularTerm (.add firstChild secondChild))
    (lobPairRightGap ruleIndex (cantorPairTerm firstChild secondChild))
  have firstShape : Provable (.equal node (.add (.successor firstChild) firstGap)) :=
    lobNode_first_gap ruleIndex firstChild secondChild
  have secondShape : Provable (.equal node (.add (.successor secondChild) secondGap)) :=
    lobNode_second_gap ruleIndex firstChild secondChild
  have firstLookup : Provable (.equal firstValue
      (lobValueTerm stepCode firstChild parameter)) :=
    lobLookupTerm_of_shape stepCode firstChild node firstGap parameter firstShape
  have secondLookup : Provable (.equal secondValue
      (lobValueTerm stepCode secondChild parameter)) :=
    lobLookupTerm_of_shape stepCode secondChild node secondGap parameter secondShape
  have changed : Provable (.equal
      (.call ruleCode (.cons ruleIndex
        (.cons firstValue (.cons secondValue (.cons parameter .nil)))))
      (.call ruleCode (.cons ruleIndex
        (.cons (lobValueTerm stepCode firstChild parameter)
          (.cons (lobValueTerm stepCode secondChild parameter)
            (.cons parameter .nil)))))) := by
    simpa [TermArgs.fromList] using
      (provable_call_congr ruleCode
        (.cons firstLookup (.cons secondLookup (.cons
          (provable_axiom (.equalityReflexive parameter)) .nil)))
        [ruleIndex])
  have result : Provable (.equal
      (lobValueTerm stepCode node parameter)
      (.call ruleCode (.cons ruleIndex
        (.cons (lobValueTerm stepCode firstChild parameter)
          (.cons (lobValueTerm stepCode secondChild parameter)
            (.cons parameter .nil)))))) :=
    provable_eq_trans (lobValueTerm_successor stepCode node parameter)
      (provable_eq_trans stepEquation changed)
  have firstConverted := provable_eq_symm
    (lobValueCode_terms stepCode firstChild parameter)
  have secondConverted := provable_eq_symm
    (lobValueCode_terms stepCode secondChild parameter)
  have target : Provable (.equal
      (.call ruleCode (.cons ruleIndex
        (.cons (lobValueTerm stepCode firstChild parameter)
          (.cons (lobValueTerm stepCode secondChild parameter)
            (.cons parameter .nil)))))
      (.call ruleCode (.cons ruleIndex
        (.cons (.call (lobValueCode stepCode)
          (.cons firstChild (.cons parameter .nil)))
        (.cons (.call (lobValueCode stepCode)
          (.cons secondChild (.cons parameter .nil)))
        (.cons parameter .nil)))))) := by
    simpa [TermArgs.fromList] using
      (provable_call_congr ruleCode
        (.cons firstConverted (.cons secondConverted (.cons
          (provable_axiom (.equalityReflexive parameter)) .nil)))
        [ruleIndex])
  exact provable_eq_trans (lobValueCode_terms stepCode node parameter)
    (provable_eq_trans result target)

end Kafes.Aritmetik
