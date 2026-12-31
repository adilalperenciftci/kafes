import AritmetikLob.AgacSaglam

namespace Kafes.Aritmetik

theorem lobCall_replace_rule (function : PRCode) (leading suffix : List Term)
    (first second : Term) :
    Provable (.implies (.equal first second)
      (.equal
        (.call function (TermArgs.fromList (leading ++ first :: suffix)))
        (.call function (TermArgs.fromList (leading ++ second :: suffix))))) := by
  let context : Term := .call function (TermArgs.fromList
    ((leading.map Term.shift) ++ .bound 0 :: (suffix.map Term.shift)))
  have instantiateContext (value : Term) :
      context.substitute (atZero value) =
        .call function (TermArgs.fromList (leading ++ value :: suffix)) := by
    simp [context, Term.substitute, TermArgs.fromList_substitute,
      List.map_append, List.map_map, Function.comp_def,
      Term.shift_instantiate, atZero]
  simpa only [instantiateContext] using
    (provable_eq_context_rule context first second)

theorem lobEq_two_under {premiseOne premiseTwo : Formula}
    {first middle last : Term}
    (one : Provable (.implies premiseOne (.equal first middle)))
    (two : Provable (.implies premiseTwo (.equal middle last))) :
    Provable (.implies premiseOne
      (.implies premiseTwo (.equal first last))) :=
  provable_compose one
    (provable_swap (provable_compose two
      (provable_eq_trans_rule first middle last)))

theorem lobNode_two_under (leafCode ruleCode : PRCode)
    (ruleIndex firstChild secondChild parameter
      firstValue secondValue target : Term)
    (computed : Provable (.equal
      (.call ruleCode (.cons ruleIndex
        (.cons firstValue (.cons secondValue (.cons parameter .nil)))))
      target)) :
    Provable (.implies
      (.equal (.call (lobTreeFunctionCode leafCode ruleCode)
        (.cons firstChild (.cons parameter .nil))) firstValue)
      (.implies
        (.equal (.call (lobTreeFunctionCode leafCode ruleCode)
          (.cons secondChild (.cons parameter .nil))) secondValue)
        (.equal (.call (lobTreeFunctionCode leafCode ruleCode)
          (.cons (lobNodeTerm ruleIndex firstChild secondChild)
            (.cons parameter .nil))) target))) := by
  let functionCode := lobTreeFunctionCode leafCode ruleCode
  let firstTerm : Term := .call functionCode
    (.cons firstChild (.cons parameter .nil))
  let secondTerm : Term := .call functionCode
    (.cons secondChild (.cons parameter .nil))
  let nodeTerm : Term := .call functionCode
    (.cons (lobNodeTerm ruleIndex firstChild secondChild)
      (.cons parameter .nil))
  let original : Term := .call ruleCode (.cons ruleIndex
    (.cons firstTerm (.cons secondTerm (.cons parameter .nil))))
  let middle : Term := .call ruleCode (.cons ruleIndex
    (.cons firstValue (.cons secondTerm (.cons parameter .nil))))
  let finalRule : Term := .call ruleCode (.cons ruleIndex
    (.cons firstValue (.cons secondValue (.cons parameter .nil))))
  have firstReplaced : Provable (.implies (.equal firstTerm firstValue)
      (.equal original middle)) := by
    simpa [original, middle, TermArgs.fromList] using
      (lobCall_replace_rule ruleCode [ruleIndex] [secondTerm, parameter]
        firstTerm firstValue)
  have secondReplaced : Provable (.implies (.equal secondTerm secondValue)
      (.equal middle finalRule)) := by
    simpa [middle, finalRule, TermArgs.fromList] using
      (lobCall_replace_rule ruleCode [ruleIndex, firstValue] [parameter]
        secondTerm secondValue)
  have first : Provable (.implies (.equal firstTerm firstValue)
      (.equal nodeTerm middle)) :=
    provable_eq_trans_under
      (provable_weaken_under
        (lobTreeNodeValue leafCode ruleCode
          ruleIndex firstChild secondChild parameter))
      firstReplaced
  have second : Provable (.implies (.equal secondTerm secondValue)
      (.equal middle target)) :=
    provable_eq_trans_under secondReplaced
      (provable_weaken_under computed)
  exact lobEq_two_under first second

end Kafes.Aritmetik
