import AritmetikLob.AgacDerleyici
import AritmetikLob.AgacDugum

namespace Kafes.Aritmetik

def lobInputCounter : LobExpr := .project 0
def lobInputState : LobExpr := .project 1
def lobInputParameter : LobExpr := .project 2

def lobPairLeftExpr (expression : LobExpr) : LobExpr :=
  .call cantorLeftCode (.cons expression .nil)

def lobPairRightExpr (expression : LobExpr) : LobExpr :=
  .call cantorRightCode (.cons expression .nil)

def lobTreeFirstChildExpr : LobExpr :=
  lobPairLeftExpr (lobPairRightExpr lobInputCounter)

def lobTreeSecondChildExpr : LobExpr :=
  lobPairRightExpr (lobPairRightExpr lobInputCounter)

def lobTreeLookupExpr (child : LobExpr) : LobExpr :=
  lobPairLeftExpr (.call lobDropCode
    (.cons (.call natSubCode
      (.cons lobInputCounter (.cons (.successor child) .nil)))
    (.cons lobInputState .nil)))

def lobTreeRuleExpr (ruleCode : PRCode) : LobExpr :=
  .call ruleCode
    (.cons (.call predecessorCode
      (.cons (lobPairLeftExpr lobInputCounter) .nil))
    (.cons (lobTreeLookupExpr lobTreeFirstChildExpr)
    (.cons (lobTreeLookupExpr lobTreeSecondChildExpr)
    (.cons lobInputParameter .nil))))

def lobTreeStepExpr (leafCode ruleCode : PRCode) : LobExpr :=
  .call zeroChoiceCode
    (.cons (lobPairLeftExpr lobInputCounter)
    (.cons (.call leafCode
      (.cons (lobPairRightExpr lobInputCounter) .nil))
    (.cons (lobTreeRuleExpr ruleCode) .nil)))

def lobTreeStepCode (leafCode ruleCode : PRCode) : PRCode :=
  (lobTreeStepExpr leafCode ruleCode).code 3

theorem lobTreeStepCode_wellFormed (leafCode ruleCode : PRCode)
    (leafWF : leafCode.WellFormed) (leafArity : leafCode.arity = 1)
    (ruleWF : ruleCode.WellFormed) (ruleArity : ruleCode.arity = 4) :
    (lobTreeStepCode leafCode ruleCode).WellFormed := by
  apply LobExpr.code_wellFormed
  have choiceArity : zeroChoiceCode.arity = 3 := rfl
  have leftArity : cantorLeftCode.arity = 1 := rfl
  have rightArity : cantorRightCode.arity = 1 := rfl
  have dropArity : lobDropCode.arity = 2 := rfl
  have subArity : natSubCode.arity = 2 := rfl
  have predecessorArity : predecessorCode.arity = 1 := rfl
  simp [lobTreeStepExpr, lobTreeRuleExpr, lobTreeLookupExpr,
    lobTreeFirstChildExpr, lobTreeSecondChildExpr,
    lobInputCounter, lobInputState, lobInputParameter,
    lobPairLeftExpr, lobPairRightExpr,
    LobExpr.WellFormed, LobExprArgs.WellFormed, LobExprArgs.length,
    zeroChoiceCode_wellFormed, cantorLeftCode_wellFormed,
    cantorRightCode_wellFormed, lobDropCode_wellFormed,
    natSubCode_wellFormed, predecessorCode_wellFormed,
    leafWF, leafArity, ruleWF, ruleArity,
    choiceArity, leftArity, rightArity, dropArity, subArity, predecessorArity]

theorem lobTreeStepCode_arity (leafCode ruleCode : PRCode) :
    (lobTreeStepCode leafCode ruleCode).arity = 3 :=
  (lobTreeStepExpr leafCode ruleCode).code_arity 3

theorem lobTreeValueCode_wellFormed (leafCode ruleCode : PRCode)
    (leafWF : leafCode.WellFormed) (leafArity : leafCode.arity = 1)
    (ruleWF : ruleCode.WellFormed) (ruleArity : ruleCode.arity = 4) :
    (lobValueCode (lobTreeStepCode leafCode ruleCode)).WellFormed :=
  lobValueCode_wellFormed (lobTreeStepCode leafCode ruleCode)
    (lobTreeStepCode_wellFormed leafCode ruleCode leafWF leafArity ruleWF ruleArity)
    (lobTreeStepCode_arity leafCode ruleCode)

def lobTreeStepValue (leafCode ruleCode : PRCode)
    (counter state parameter : Nat) : Nat :=
  if cantorLeft counter = 0 then leafCode.eval [cantorRight counter]
  else ruleCode.eval
    [cantorLeft counter - 1,
      cantorLeft (lobDropValue
        (counter - (cantorLeft (cantorRight counter) + 1)) state),
      cantorLeft (lobDropValue
        (counter - (cantorRight (cantorRight counter) + 1)) state),
      parameter]

theorem lobTreeStepCode_eval (leafCode ruleCode : PRCode)
    (counter state parameter : Nat) :
    (lobTreeStepCode leafCode ruleCode).eval [counter, state, parameter] =
      lobTreeStepValue leafCode ruleCode counter state parameter := by
  simp [lobTreeStepCode, lobTreeStepExpr, lobTreeRuleExpr,
    lobTreeLookupExpr, lobTreeFirstChildExpr, lobTreeSecondChildExpr,
    lobInputCounter, lobInputState, lobInputParameter,
    lobPairLeftExpr, lobPairRightExpr,
    LobExpr.code_eval, LobExpr.value, LobExprArgs.values,
    lobTreeStepValue, cantorLeftCode_eval, cantorRightCode_eval,
    lobDropCode_eval, natSubCode_eval, predecessorCode_eval,
    zeroChoiceCode_eval]

theorem lobHistoryValue_successor (stepCode : PRCode)
    (counter parameter : Nat) :
    lobHistoryValue stepCode (counter + 1) parameter =
      cantorPair (stepCode.eval
        [counter, lobHistoryValue stepCode counter parameter, parameter])
        (lobHistoryValue stepCode counter parameter) := rfl

theorem lobTreeValueCode_eval (leafCode ruleCode : PRCode)
    (counter parameter : Nat) :
    (lobValueCode (lobTreeStepCode leafCode ruleCode)).eval
        [counter, parameter] =
      lobTreeStepValue leafCode ruleCode counter
        (lobHistoryValue (lobTreeStepCode leafCode ruleCode) counter parameter)
        parameter := by
  rw [lobValueCode_eval, lobHistoryValue_successor, cantorLeft_pair]
  exact lobTreeStepCode_eval leafCode ruleCode counter _ parameter

theorem lobDropHistoryValue (stepCode : PRCode) (steps : Nat) :
    ∀ counter parameter,
      lobDropValue steps (lobHistoryValue stepCode (counter + steps) parameter) =
        lobHistoryValue stepCode counter parameter := by
  induction steps with
  | zero =>
      intro counter parameter
      rfl
  | succ steps hypothesis =>
      intro counter parameter
      change cantorRight (lobDropValue steps
        (lobHistoryValue stepCode (counter + (steps + 1)) parameter)) =
          lobHistoryValue stepCode counter parameter
      have rearranged : counter + (steps + 1) = (counter + 1) + steps := by
        omega
      rw [rearranged, hypothesis (counter + 1) parameter,
        lobHistoryValue_successor, cantorRight_pair]

theorem lobLookupValue_of_lt (stepCode : PRCode)
    (child counter parameter : Nat) (less : child < counter) :
    cantorLeft (lobDropValue (counter - (child + 1))
      (lobHistoryValue stepCode counter parameter)) =
      (lobValueCode stepCode).eval [child, parameter] := by
  have shape : (child + 1) + (counter - (child + 1)) = counter := by
    omega
  have restored := lobDropHistoryValue stepCode
    (counter - (child + 1)) (child + 1) parameter
  rw [shape] at restored
  calc
    cantorLeft (lobDropValue (counter - (child + 1))
      (lobHistoryValue stepCode counter parameter)) =
        cantorLeft (lobHistoryValue stepCode (child + 1) parameter) :=
          congrArg cantorLeft restored
    _ = (lobValueCode stepCode).eval [child, parameter] := by
      rw [lobValueCode_eval]

theorem lobTreeValueCode_leaf_eval (leafCode ruleCode : PRCode)
    (leaf parameter : Nat) :
    (lobValueCode (lobTreeStepCode leafCode ruleCode)).eval
        [cantorPair 0 leaf, parameter] = leafCode.eval [leaf] := by
  simp [lobTreeValueCode_eval, lobTreeStepValue,
    cantorLeft_pair, cantorRight_pair]

theorem lobTreeValueCode_node_eval (leafCode ruleCode : PRCode)
    (ruleIndex firstChild secondChild parameter : Nat) :
    (lobValueCode (lobTreeStepCode leafCode ruleCode)).eval
        [lobNodeNumber ruleIndex firstChild secondChild, parameter] =
      ruleCode.eval
        [ruleIndex,
          (lobValueCode (lobTreeStepCode leafCode ruleCode)).eval
            [firstChild, parameter],
          (lobValueCode (lobTreeStepCode leafCode ruleCode)).eval
            [secondChild, parameter],
          parameter] := by
  let stepCode := lobTreeStepCode leafCode ruleCode
  let node := lobNodeNumber ruleIndex firstChild secondChild
  have children := lobNode_children_lt ruleIndex firstChild secondChild
  have leftLookup := lobLookupValue_of_lt stepCode
    firstChild node parameter children.1
  have rightLookup := lobLookupValue_of_lt stepCode
    secondChild node parameter children.2
  rw [lobTreeValueCode_eval leafCode ruleCode node parameter]
  unfold lobTreeStepValue
  have leftNode : cantorLeft node = ruleIndex + 1 := by
    simp [node, lobNodeNumber, cantorLeft_pair]
  have rightNode : cantorRight node =
      cantorPair firstChild secondChild := by
    simp [node, lobNodeNumber, cantorRight_pair]
  rw [leftNode, rightNode, cantorLeft_pair, cantorRight_pair]
  simp only [Nat.add_sub_cancel_right, Nat.succ_ne_zero, ↓reduceIte]
  dsimp [node, stepCode] at leftLookup rightLookup
  rw [leftLookup, rightLookup]

def lobTreeStepTerm (leafCode ruleCode : PRCode)
    (counter state parameter : Term) : Term :=
  zeroChoiceTerm (cantorLeftTerm counter)
    (.call leafCode (.cons (cantorRightTerm counter) .nil))
    (.call ruleCode (.cons (predecessorTerm (cantorLeftTerm counter))
      (.cons (lobLookupTerm (cantorLeftTerm (cantorRightTerm counter))
        counter state)
      (.cons (lobLookupTerm (cantorRightTerm (cantorRightTerm counter))
        counter state)
      (.cons parameter .nil)))))

theorem lobTreeStepCode_terms (leafCode ruleCode : PRCode)
    (counter state parameter : Term) :
    Provable (.equal
      (lobStepTerm (lobTreeStepCode leafCode ruleCode) counter state parameter)
      (lobTreeStepTerm leafCode ruleCode counter state parameter)) := by
  simpa [lobStepTerm, lobTreeStepCode, lobTreeStepExpr, lobTreeRuleExpr,
    lobTreeLookupExpr, lobTreeFirstChildExpr, lobTreeSecondChildExpr,
    lobInputCounter, lobInputState, lobInputParameter,
    lobPairLeftExpr, lobPairRightExpr, lobTreeStepTerm,
    LobExpr.term, LobExprArgs.terms, TermArgs.fromList,
    cantorLeftTerm, cantorRightTerm, predecessorTerm,
    lobLookupTerm, lobDropTerm, natSubTerm, zeroChoiceTerm,
    TermArgs.get, TermArgs.first] using
    (LobExpr.provable_code (lobTreeStepExpr leafCode ruleCode) 3
      (.cons counter (.cons state (.cons parameter .nil))))

theorem lobTreeStepNode_terms (leafCode ruleCode : PRCode)
    (ruleIndex firstChild secondChild parameter : Term) :
    Provable (.equal
      (lobStepTerm (lobTreeStepCode leafCode ruleCode)
        (lobNodeTerm ruleIndex firstChild secondChild)
        (lobHistoryTerm (lobTreeStepCode leafCode ruleCode)
          (lobNodeTerm ruleIndex firstChild secondChild) parameter) parameter)
      (.call ruleCode (.cons ruleIndex
        (.cons (lobLookupTerm firstChild
          (lobNodeTerm ruleIndex firstChild secondChild)
          (lobHistoryTerm (lobTreeStepCode leafCode ruleCode)
            (lobNodeTerm ruleIndex firstChild secondChild) parameter))
        (.cons (lobLookupTerm secondChild
          (lobNodeTerm ruleIndex firstChild secondChild)
          (lobHistoryTerm (lobTreeStepCode leafCode ruleCode)
            (lobNodeTerm ruleIndex firstChild secondChild) parameter))
        (.cons parameter .nil)))))) := by
  let stepCode := lobTreeStepCode leafCode ruleCode
  let node := lobNodeTerm ruleIndex firstChild secondChild
  let state := lobHistoryTerm stepCode node parameter
  let leftChild := cantorLeftTerm (cantorRightTerm node)
  let rightChild := cantorRightTerm (cantorRightTerm node)
  let index := predecessorTerm (cantorLeftTerm node)
  let leaf : Term := .call leafCode (.cons (cantorRightTerm node) .nil)
  let branch : Term := .call ruleCode (.cons index
    (.cons (lobLookupTerm leftChild node state)
    (.cons (lobLookupTerm rightChild node state)
      (.cons parameter .nil))))
  have leftShape : Provable (.equal (cantorLeftTerm node)
      (.successor ruleIndex)) :=
    cantorLeftTerm_pair_terms (.successor ruleIndex)
      (cantorPairTerm firstChild secondChild)
  have chosen : Provable (.equal
      (lobTreeStepTerm leafCode ruleCode node state parameter) branch) :=
    zeroChoiceTerm_of_successor ruleIndex leaf branch leftShape
  have pairShape : Provable (.equal (cantorRightTerm node)
      (cantorPairTerm firstChild secondChild)) :=
    cantorRightTerm_pair_terms (.successor ruleIndex)
      (cantorPairTerm firstChild secondChild)
  have indexShape : Provable (.equal index ruleIndex) := by
    have converted : Provable (.equal index
        (predecessorTerm (.successor ruleIndex))) := by
      simpa [index, predecessorTerm, TermArgs.fromList] using
        (provable_call_replace predecessorCode [] [] leftShape)
    exact provable_eq_trans converted
      (predecessorTerm_successor ruleIndex)
  have firstShape : Provable (.equal leftChild firstChild) := by
    have converted : Provable (.equal leftChild
        (cantorLeftTerm (cantorPairTerm firstChild secondChild))) := by
      simpa [leftChild, cantorLeftTerm, TermArgs.fromList] using
        (provable_call_replace cantorLeftCode [] [] pairShape)
    exact provable_eq_trans converted
      (cantorLeftTerm_pair_terms firstChild secondChild)
  have secondShape : Provable (.equal rightChild secondChild) := by
    have converted : Provable (.equal rightChild
        (cantorRightTerm (cantorPairTerm firstChild secondChild))) := by
      simpa [rightChild, cantorRightTerm, TermArgs.fromList] using
        (provable_call_replace cantorRightCode [] [] pairShape)
    exact provable_eq_trans converted
      (cantorRightTerm_pair_terms firstChild secondChild)
  have firstLookup : Provable (.equal
      (lobLookupTerm leftChild node state)
      (lobLookupTerm firstChild node state)) := by
    let context : Term := lobLookupTerm (.bound 0) node.shift state.shift
    simpa [context, lobLookupTerm, cantorLeftTerm, lobDropTerm,
      natSubTerm, Term.substitute, TermArgs.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context context leftChild firstChild firstShape)
  have secondLookup : Provable (.equal
      (lobLookupTerm rightChild node state)
      (lobLookupTerm secondChild node state)) := by
    let context : Term := lobLookupTerm (.bound 0) node.shift state.shift
    simpa [context, lobLookupTerm, cantorLeftTerm, lobDropTerm,
      natSubTerm, Term.substitute, TermArgs.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context context rightChild secondChild secondShape)
  have converted : Provable (.equal branch
      (.call ruleCode (.cons ruleIndex
        (.cons (lobLookupTerm firstChild node state)
        (.cons (lobLookupTerm secondChild node state)
        (.cons parameter .nil)))))) := by
    simpa [branch, TermArgs.fromList] using
      (provable_call_congr ruleCode
        (.cons indexShape (.cons firstLookup (.cons secondLookup
          (.cons (provable_axiom (.equalityReflexive parameter)) .nil)))) [])
  exact provable_eq_trans
    (lobTreeStepCode_terms leafCode ruleCode node state parameter)
    (provable_eq_trans chosen converted)

theorem lobTreeNodeValue (leafCode ruleCode : PRCode)
    (ruleIndex firstChild secondChild parameter : Term) :
    Provable (.equal
      (.call (lobValueCode (lobTreeStepCode leafCode ruleCode))
        (.cons (lobNodeTerm ruleIndex firstChild secondChild)
          (.cons parameter .nil)))
      (.call ruleCode (.cons ruleIndex
        (.cons (.call (lobValueCode (lobTreeStepCode leafCode ruleCode))
          (.cons firstChild (.cons parameter .nil)))
        (.cons (.call (lobValueCode (lobTreeStepCode leafCode ruleCode))
          (.cons secondChild (.cons parameter .nil)))
        (.cons parameter .nil)))))) :=
  lobNodeValue_of_step (lobTreeStepCode leafCode ruleCode) ruleCode
    ruleIndex firstChild secondChild parameter
    (lobTreeStepNode_terms leafCode ruleCode
      ruleIndex firstChild secondChild parameter)

end Kafes.Aritmetik
