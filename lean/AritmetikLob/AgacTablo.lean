import AritmetikLob.AgacAralik

namespace Kafes.Aritmetik

def lobDropStepCode : PRCode :=
  .composition cantorRightCode (.cons (.projection 3 1) .nil) 3

def lobDropCode : PRCode :=
  .recursion (.projection 1 0) lobDropStepCode 1

def lobHistoryStepCode (stepCode : PRCode) : PRCode :=
  .composition cantorPairCode
    (.cons stepCode (.cons (.projection 3 1) .nil)) 3

def lobHistoryCode (stepCode : PRCode) : PRCode :=
  .recursion (.zero 1) (lobHistoryStepCode stepCode) 1

def lobSuccessorInputCode : PRCode :=
  .composition .successor (.cons (.projection 2 0) .nil) 2

def lobHistoryInputCode (stepCode : PRCode) : PRCode :=
  .composition (lobHistoryCode stepCode)
    (.cons lobSuccessorInputCode (.cons (.projection 2 1) .nil)) 2

def lobValueCode (stepCode : PRCode) : PRCode :=
  .composition cantorLeftCode (.cons (lobHistoryInputCode stepCode) .nil) 2

def lobDropTerm (steps state : Term) : Term :=
  .call lobDropCode (.cons steps (.cons state .nil))

def lobHistoryTerm (stepCode : PRCode) (counter parameter : Term) : Term :=
  .call (lobHistoryCode stepCode) (.cons counter (.cons parameter .nil))

def lobStepTerm (stepCode : PRCode)
    (counter previous parameter : Term) : Term :=
  .call stepCode (.cons counter (.cons previous (.cons parameter .nil)))

def lobValueTerm (stepCode : PRCode) (index parameter : Term) : Term :=
  cantorLeftTerm (lobHistoryTerm stepCode (.successor index) parameter)

def lobLookupTerm (index counter state : Term) : Term :=
  cantorLeftTerm (lobDropTerm (natSubTerm counter (.successor index)) state)

def lobDropValue (steps state : Nat) : Nat :=
  steps.rec state (fun _ previous => cantorRight previous)

def lobHistoryValue (stepCode : PRCode) (counter parameter : Nat) : Nat :=
  counter.rec 0 (fun index previous =>
    cantorPair (stepCode.eval [index, previous, parameter]) previous)

theorem lobDropCode_wellFormed : lobDropCode.WellFormed := by
  have rightArity : cantorRightCode.arity = 1 := rfl
  simp [lobDropCode, lobDropStepCode, PRCode.WellFormed,
    PRArgs.WellFormed, PRArgs.length,
    cantorRightCode_wellFormed, rightArity] <;> simp [PRCode.arity]

theorem lobHistoryCode_wellFormed (stepCode : PRCode)
    (wellFormed : stepCode.WellFormed) (arity : stepCode.arity = 3) :
    (lobHistoryCode stepCode).WellFormed := by
  have pairArity : cantorPairCode.arity = 2 := rfl
  simp [lobHistoryCode, lobHistoryStepCode, PRCode.WellFormed,
    PRArgs.WellFormed, PRArgs.length,
    cantorPairCode_wellFormed, pairArity, wellFormed, arity] <;>
    simp [PRCode.arity]

theorem lobValueCode_wellFormed (stepCode : PRCode)
    (wellFormed : stepCode.WellFormed) (arity : stepCode.arity = 3) :
    (lobValueCode stepCode).WellFormed := by
  have leftArity : cantorLeftCode.arity = 1 := rfl
  have historyArity : (lobHistoryCode stepCode).arity = 2 := rfl
  simp [lobValueCode, lobHistoryInputCode, lobSuccessorInputCode,
    PRCode.WellFormed, PRArgs.WellFormed, PRArgs.length,
    cantorLeftCode_wellFormed, lobHistoryCode_wellFormed stepCode wellFormed arity,
    leftArity, historyArity] <;> simp [PRCode.arity]

theorem lobValueCode_arity (stepCode : PRCode) :
    (lobValueCode stepCode).arity = 2 := rfl

theorem lobDropCode_eval (steps state : Nat) :
    lobDropCode.eval [steps, state] = lobDropValue steps state := by
  change Nat.rec (motive := fun _ => Nat) state
      (fun index previous => lobDropStepCode.eval [index, previous, state]) steps =
    Nat.rec (motive := fun _ => Nat) state
      (fun _ previous => cantorRight previous) steps
  simp [lobDropStepCode, PRCode.eval, PRArgs.eval, cantorRightCode_eval]

theorem lobHistoryCode_eval (stepCode : PRCode)
    (counter parameter : Nat) :
    (lobHistoryCode stepCode).eval [counter, parameter] =
      lobHistoryValue stepCode counter parameter := by
  change Nat.rec (motive := fun _ => Nat) 0
      (fun index previous =>
        (lobHistoryStepCode stepCode).eval [index, previous, parameter]) counter =
    Nat.rec (motive := fun _ => Nat) 0
      (fun index previous =>
        cantorPair (stepCode.eval [index, previous, parameter]) previous) counter
  simp [lobHistoryStepCode, PRCode.eval, PRArgs.eval, cantorPairCode_eval]

theorem lobValueCode_eval (stepCode : PRCode) (index parameter : Nat) :
    (lobValueCode stepCode).eval [index, parameter] =
      cantorLeft (lobHistoryValue stepCode (index + 1) parameter) := by
  simp [lobValueCode, lobHistoryInputCode, lobSuccessorInputCode,
    PRCode.eval, PRArgs.eval, lobHistoryCode_eval, cantorLeftCode_eval]

theorem lobDropTerm_zero (state : Term) :
    Provable (.equal (lobDropTerm .zero state) state) := by
  have recurrence : Provable (.equal (lobDropTerm .zero state)
      (.call (.projection 1 0) (.cons state .nil))) := by
    simpa only [lobDropTerm, lobDropCode, AxiomCode.formula] using
      (provable_axiom (.primitiveRecursionZero
        (.projection 1 0) lobDropStepCode 1 (.cons state .nil)))
  exact provable_eq_trans recurrence
    (by simpa [AxiomCode.formula, TermArgs.get, TermArgs.first] using
      (provable_axiom (.primitiveProjection 1 0 (.cons state .nil))))

theorem lobDropTerm_successor (steps state : Term) :
    Provable (.equal (lobDropTerm (.successor steps) state)
      (cantorRightTerm (lobDropTerm steps state))) := by
  let arguments : TermArgs :=
    .cons steps (.cons (lobDropTerm steps state) (.cons state .nil))
  let projected : Term := .call (.projection 3 1) arguments
  have recurrence : Provable (.equal
      (lobDropTerm (.successor steps) state)
      (.call lobDropStepCode arguments)) := by
    simpa only [lobDropTerm, lobDropCode, arguments,
      AxiomCode.formula] using
      (provable_axiom (.primitiveRecursionSuccessor
        (.projection 1 0) lobDropStepCode 1 steps (.cons state .nil)))
  have composition : Provable (.equal
      (.call lobDropStepCode arguments)
      (cantorRightTerm projected)) := by
    simpa [lobDropStepCode, cantorRightTerm, projected,
      AxiomCode.formula, PRArgs.composed] using
      (provable_axiom (.primitiveComposition cantorRightCode
        (.cons (.projection 3 1) .nil) 3 arguments))
  have projection : Provable (.equal projected (lobDropTerm steps state)) := by
    simpa [projected, arguments, AxiomCode.formula,
      TermArgs.get, TermArgs.first] using
      (provable_axiom (.primitiveProjection 3 1 arguments))
  have converted : Provable (.equal (cantorRightTerm projected)
      (cantorRightTerm (lobDropTerm steps state))) := by
    simpa [cantorRightTerm, TermArgs.fromList] using
      (provable_call_replace cantorRightCode [] [] projection)
  exact provable_eq_trans recurrence
    (provable_eq_trans composition converted)

theorem lobHistoryTerm_zero (stepCode : PRCode) (parameter : Term) :
    Provable (.equal (lobHistoryTerm stepCode .zero parameter) .zero) := by
  have recurrence : Provable (.equal
      (lobHistoryTerm stepCode .zero parameter)
      (.call (.zero 1) (.cons parameter .nil))) := by
    simpa only [lobHistoryTerm, lobHistoryCode, AxiomCode.formula] using
      (provable_axiom (.primitiveRecursionZero
        (.zero 1) (lobHistoryStepCode stepCode) 1 (.cons parameter .nil)))
  exact provable_eq_trans recurrence
    (provable_axiom (.primitiveZero 1 (.cons parameter .nil)))

theorem lobHistoryTerm_successor (stepCode : PRCode)
    (counter parameter : Term) :
    Provable (.equal (lobHistoryTerm stepCode (.successor counter) parameter)
      (cantorPairTerm
        (lobStepTerm stepCode counter (lobHistoryTerm stepCode counter parameter)
          parameter)
        (lobHistoryTerm stepCode counter parameter))) := by
  let previous : Term := lobHistoryTerm stepCode counter parameter
  let arguments : TermArgs :=
    .cons counter (.cons previous (.cons parameter .nil))
  let projected : Term := .call (.projection 3 1) arguments
  have recurrence : Provable (.equal
      (lobHistoryTerm stepCode (.successor counter) parameter)
      (.call (lobHistoryStepCode stepCode) arguments)) := by
    simpa only [lobHistoryTerm, lobHistoryCode, arguments, previous,
      AxiomCode.formula] using
      (provable_axiom (.primitiveRecursionSuccessor
        (.zero 1) (lobHistoryStepCode stepCode) 1 counter
        (.cons parameter .nil)))
  have composition : Provable (.equal
      (.call (lobHistoryStepCode stepCode) arguments)
      (cantorPairTerm (lobStepTerm stepCode counter previous parameter)
        projected)) := by
    simpa [lobHistoryStepCode, cantorPairTerm, lobStepTerm,
      projected, AxiomCode.formula, PRArgs.composed] using
      (provable_axiom (.primitiveComposition cantorPairCode
        (.cons stepCode (.cons (.projection 3 1) .nil)) 3 arguments))
  have projection : Provable (.equal projected previous) := by
    simpa [projected, arguments, AxiomCode.formula,
      TermArgs.get, TermArgs.first] using
      (provable_axiom (.primitiveProjection 3 1 arguments))
  have converted : Provable (.equal
      (cantorPairTerm (lobStepTerm stepCode counter previous parameter)
        projected)
      (cantorPairTerm (lobStepTerm stepCode counter previous parameter)
        previous)) := by
    simpa [cantorPairTerm, TermArgs.fromList] using
      (provable_call_replace cantorPairCode
        [lobStepTerm stepCode counter previous parameter] [] projection)
  exact provable_eq_trans recurrence
    (provable_eq_trans composition converted)

theorem lobHistoryRight_successor (stepCode : PRCode)
    (counter parameter : Term) :
    Provable (.equal
      (cantorRightTerm (lobHistoryTerm stepCode (.successor counter) parameter))
      (lobHistoryTerm stepCode counter parameter)) := by
  let previous : Term := lobHistoryTerm stepCode counter parameter
  let nextValue : Term := lobStepTerm stepCode counter previous parameter
  have history := lobHistoryTerm_successor stepCode counter parameter
  have converted : Provable (.equal
      (cantorRightTerm (lobHistoryTerm stepCode (.successor counter) parameter))
      (cantorRightTerm (cantorPairTerm nextValue previous))) := by
    simpa [cantorRightTerm, TermArgs.fromList] using
      (provable_call_replace cantorRightCode [] [] history)
  exact provable_eq_trans converted
    (cantorRightTerm_pair_terms nextValue previous)

theorem lobValueTerm_successor (stepCode : PRCode)
    (index parameter : Term) :
    Provable (.equal (lobValueTerm stepCode index parameter)
      (lobStepTerm stepCode index
        (lobHistoryTerm stepCode index parameter) parameter)) := by
  let previous := lobHistoryTerm stepCode index parameter
  let result := lobStepTerm stepCode index previous parameter
  have unfolded : Provable (.equal
      (cantorLeftTerm (lobHistoryTerm stepCode (.successor index) parameter))
      (cantorLeftTerm (cantorPairTerm result previous))) := by
    simpa [cantorLeftTerm, TermArgs.fromList] using
      (provable_call_replace cantorLeftCode [] []
        (lobHistoryTerm_successor stepCode index parameter))
  exact provable_eq_trans unfolded (cantorLeftTerm_pair_terms result previous)

theorem lobSuccessorInputCode_terms (index parameter : Term) :
    Provable (.equal
      (.call lobSuccessorInputCode (.cons index (.cons parameter .nil)))
      (.successor index)) := by
  let arguments : TermArgs := .cons index (.cons parameter .nil)
  let projected : Term := .call (.projection 2 0) arguments
  have composed : Provable (.equal (.call lobSuccessorInputCode arguments)
      (.call .successor (.cons projected .nil))) := by
    simpa [lobSuccessorInputCode, AxiomCode.formula, PRArgs.composed] using
      (provable_axiom (.primitiveComposition .successor
        (.cons (.projection 2 0) .nil) 2 arguments))
  have successor : Provable (.equal (.call .successor (.cons projected .nil))
      (.successor projected)) :=
    provable_axiom (.primitiveSuccessor (.cons projected .nil))
  have projection : Provable (.equal projected index) := by
    simpa [projected, arguments, AxiomCode.formula, TermArgs.get,
      TermArgs.first] using (provable_axiom (.primitiveProjection 2 0 arguments))
  exact provable_eq_trans (provable_eq_trans composed successor)
    (provable_eq_successor projection)

theorem lobHistoryInputCode_terms (stepCode : PRCode)
    (index parameter : Term) :
    Provable (.equal
      (.call (lobHistoryInputCode stepCode)
        (.cons index (.cons parameter .nil)))
      (lobHistoryTerm stepCode (.successor index) parameter)) := by
  let arguments : TermArgs := .cons index (.cons parameter .nil)
  let projected : Term := .call (.projection 2 1) arguments
  let incremented : Term := .call lobSuccessorInputCode arguments
  have composed : Provable (.equal
      (.call (lobHistoryInputCode stepCode) arguments)
      (lobHistoryTerm stepCode incremented projected)) := by
    simpa [lobHistoryInputCode, lobHistoryTerm, AxiomCode.formula,
      PRArgs.composed] using
      (provable_axiom (.primitiveComposition (lobHistoryCode stepCode)
        (.cons lobSuccessorInputCode (.cons (.projection 2 1) .nil))
        2 arguments))
  have projection : Provable (.equal projected parameter) := by
    simpa [projected, arguments, AxiomCode.formula, TermArgs.get,
      TermArgs.first] using (provable_axiom (.primitiveProjection 2 1 arguments))
  have converted : Provable (.equal
      (lobHistoryTerm stepCode incremented projected)
      (lobHistoryTerm stepCode (.successor index) parameter)) := by
    simpa [lobHistoryTerm, TermArgs.fromList] using
      (provable_call_congr (lobHistoryCode stepCode)
        (.cons (lobSuccessorInputCode_terms index parameter)
          (.cons projection .nil)) [])
  exact provable_eq_trans composed converted

theorem lobValueCode_terms (stepCode : PRCode) (index parameter : Term) :
    Provable (.equal
      (.call (lobValueCode stepCode) (.cons index (.cons parameter .nil)))
      (lobValueTerm stepCode index parameter)) := by
  let arguments : TermArgs := .cons index (.cons parameter .nil)
  let inner : Term := .call (lobHistoryInputCode stepCode) arguments
  have composed : Provable (.equal
      (.call (lobValueCode stepCode) arguments) (cantorLeftTerm inner)) := by
    simpa [lobValueCode, cantorLeftTerm, AxiomCode.formula,
      PRArgs.composed] using
      (provable_axiom (.primitiveComposition cantorLeftCode
        (.cons (lobHistoryInputCode stepCode) .nil) 2 arguments))
  have converted : Provable (.equal (cantorLeftTerm inner)
      (lobValueTerm stepCode index parameter)) := by
    simpa [lobValueTerm, cantorLeftTerm, TermArgs.fromList] using
      (provable_call_replace cantorLeftCode [] []
        (lobHistoryInputCode_terms stepCode index parameter))
  exact provable_eq_trans composed converted

theorem lobDropHistory_base_terms (stepCode : PRCode)
    (counter parameter : Term) :
    Provable (.equal
      (lobDropTerm .zero (lobHistoryTerm stepCode (.add counter .zero) parameter))
      (lobHistoryTerm stepCode counter parameter)) := by
  have history : Provable (.equal
      (lobHistoryTerm stepCode (.add counter .zero) parameter)
      (lobHistoryTerm stepCode counter parameter)) := by
    simpa [lobHistoryTerm, TermArgs.fromList] using
      (provable_call_replace (lobHistoryCode stepCode) [] [parameter]
        (provable_axiom (.additionZero counter)))
  exact provable_eq_trans
    (lobDropTerm_zero (lobHistoryTerm stepCode (.add counter .zero) parameter))
    history

theorem lobDropHistory_successor_terms (stepCode : PRCode)
    (steps counter parameter : Term) :
    Provable (.equal
      (lobDropTerm (.successor steps)
        (lobHistoryTerm stepCode (.add counter (.successor steps)) parameter))
      (cantorRightTerm (lobDropTerm steps
        (lobHistoryTerm stepCode (.add (.successor counter) steps) parameter)))) := by
  have rearranged : Provable (.equal
      (.add counter (.successor steps))
      (.add (.successor counter) steps)) :=
    provable_eq_trans (provable_axiom (.additionSuccessor counter steps))
      (provable_eq_symm (additionSuccessorLeft_terms counter steps))
  have history : Provable (.equal
      (lobHistoryTerm stepCode (.add counter (.successor steps)) parameter)
      (lobHistoryTerm stepCode (.add (.successor counter) steps) parameter)) := by
    simpa [lobHistoryTerm, TermArgs.fromList] using
      (provable_call_replace (lobHistoryCode stepCode) [] [parameter] rearranged)
  have changed : Provable (.equal
      (lobDropTerm (.successor steps)
        (lobHistoryTerm stepCode (.add counter (.successor steps)) parameter))
      (lobDropTerm (.successor steps)
        (lobHistoryTerm stepCode (.add (.successor counter) steps) parameter))) := by
    simpa [lobDropTerm, TermArgs.fromList] using
      (provable_call_replace lobDropCode [.successor steps] [] history)
  exact provable_eq_trans changed
    (lobDropTerm_successor steps
      (lobHistoryTerm stepCode (.add (.successor counter) steps) parameter))

def lobDropHistoryBody (stepCode : PRCode) : Formula :=
  .universal (.equal
    (lobDropTerm (.bound 1)
      (lobHistoryTerm stepCode (.add (.bound 0) (.bound 1)) (.bound 2)))
    (lobHistoryTerm stepCode (.bound 0) (.bound 2)))

theorem lobDropHistory_base (stepCode : PRCode) :
    Provable ((lobDropHistoryBody stepCode).instantiate .zero) := by
  have given := provable_universal
    (lobDropHistory_base_terms stepCode (.bound 0) (.bound 1))
  simpa [lobDropHistoryBody, lobDropTerm, lobHistoryTerm,
    Formula.instantiate, Formula.substitute,
    underBinder, atZero, Term.shift, Term.substitute, TermArgs.substitute] using given

theorem lobDropHistory_step (stepCode : PRCode) :
    Provable (.implies (lobDropHistoryBody stepCode)
      ((lobDropHistoryBody stepCode).substitute atSuccessor)) := by
  let body := lobDropHistoryBody stepCode
  let steps : Term := .bound 1
  let counter : Term := .bound 0
  let parameter : Term := .bound 2
  let future := lobHistoryTerm stepCode (.add (.successor counter) steps) parameter
  let previous := lobHistoryTerm stepCode (.successor counter) parameter
  let child := lobDropTerm steps future
  let after : Formula := .equal
    (lobDropTerm (.successor steps)
      (lobHistoryTerm stepCode (.add counter (.successor steps)) parameter))
    (lobHistoryTerm stepCode counter parameter)
  have inductionRule : Provable (.implies body.shift (.equal child previous)) := by
    let shifted : Formula := .equal
      (lobDropTerm (.bound 2)
        (lobHistoryTerm stepCode (.add (.bound 0) (.bound 2)) (.bound 3)))
      (lobHistoryTerm stepCode (.bound 0) (.bound 3))
    simpa [body, lobDropHistoryBody, lobDropTerm, lobHistoryTerm,
      shifted, steps, counter, parameter, child, future, previous,
      AxiomCode.formula, Formula.shift, Formula.instantiate,
      Formula.substitute, underBinder, atZero,
      Term.shift, Term.substitute, TermArgs.substitute] using
      (provable_axiom (.universalEliminate shifted (.successor counter)))
  have lifted : Provable (.implies body.shift
      (.equal (cantorRightTerm child) (cantorRightTerm previous))) := by
    simpa [cantorRightTerm, Term.substitute, TermArgs.substitute,
      Term.shift_instantiate, atZero] using
      (provable_eq_context_under (cantorRightTerm (.bound 0))
        child previous inductionRule)
  have first : Provable (.implies body.shift
      (.equal (lobDropTerm (.successor steps)
        (lobHistoryTerm stepCode (.add counter (.successor steps)) parameter))
        (cantorRightTerm child))) :=
    provable_weaken_under
      (lobDropHistory_successor_terms stepCode steps counter parameter)
  have last : Provable (.implies body.shift
      (.equal (cantorRightTerm previous)
        (lobHistoryTerm stepCode counter parameter))) :=
    provable_weaken_under (lobHistoryRight_successor stepCode counter parameter)
  have result : Provable (.implies body.shift after) :=
    provable_eq_trans_under (provable_eq_trans_under first lifted) last
  have generalized : Provable (.implies body (.universal after)) :=
    provable_universal_under_shift body after (provable_universal result)
  simpa [body, lobDropHistoryBody, lobDropTerm, lobHistoryTerm,
    after, steps, counter, parameter,
    Formula.substitute, underBinder, atSuccessor,
    Term.shift, Term.substitute, TermArgs.substitute] using generalized

theorem lobDropHistory_universal (stepCode : PRCode) :
    Provable (.universal (.universal (lobDropHistoryBody stepCode))) := by
  have result : Provable (.universal (lobDropHistoryBody stepCode)) :=
    provable_mp (provable_mp
      (provable_axiom (.induction (lobDropHistoryBody stepCode)))
      (lobDropHistory_base stepCode))
      (provable_universal (lobDropHistory_step stepCode))
  exact provable_universal result

theorem lobDropHistory_terms (stepCode : PRCode)
    (steps counter parameter : Term) :
    Provable (.equal (lobDropTerm steps
      (lobHistoryTerm stepCode (.add counter steps) parameter))
      (lobHistoryTerm stepCode counter parameter)) := by
  have first := provable_universal_instantiate
    (.universal (lobDropHistoryBody stepCode)) parameter
      (lobDropHistory_universal stepCode)
  have second := provable_universal_instantiate _ steps first
  have third := provable_universal_instantiate _ counter second
  simpa [lobDropHistoryBody, lobDropTerm, lobHistoryTerm,
    Formula.instantiate, Formula.substitute,
    Term.shift_substitute, Term.shift_instantiate,
    underBinder, atZero, Term.substitute, TermArgs.substitute] using third

theorem lobLookupTerm_of_gap (stepCode : PRCode)
    (index gap parameter : Term) :
    Provable (.equal
      (lobLookupTerm index (.add (.successor index) gap)
        (lobHistoryTerm stepCode (.add (.successor index) gap) parameter))
      (lobValueTerm stepCode index parameter)) := by
  let state := lobHistoryTerm stepCode (.add (.successor index) gap) parameter
  have distance : Provable (.equal
      (lobDropTerm
        (natSubTerm (.add (.successor index) gap) (.successor index)) state)
      (lobDropTerm gap state)) := by
    simpa [lobDropTerm, TermArgs.fromList] using
      (provable_call_replace lobDropCode [] [state]
        (natSubTerm_add_left (.successor index) gap))
  have restored : Provable (.equal
      (lobDropTerm gap state)
      (lobHistoryTerm stepCode (.successor index) parameter)) :=
    lobDropHistory_terms stepCode gap (.successor index) parameter
  have result := provable_eq_trans distance restored
  simpa [lobLookupTerm, lobValueTerm, state, cantorLeftTerm,
    TermArgs.fromList] using
    (provable_call_replace cantorLeftCode [] [] result)

theorem lobLookupTerm_of_shape (stepCode : PRCode)
    (index counter gap parameter : Term)
    (shape : Provable (.equal counter (.add (.successor index) gap))) :
    Provable (.equal
      (lobLookupTerm index counter
        (lobHistoryTerm stepCode counter parameter))
      (lobValueTerm stepCode index parameter)) := by
  let context : Term := lobLookupTerm index.shift (.bound 0)
    (lobHistoryTerm stepCode (.bound 0) parameter.shift)
  have changed : Provable (.equal
      (lobLookupTerm index counter
        (lobHistoryTerm stepCode counter parameter))
      (lobLookupTerm index (.add (.successor index) gap)
        (lobHistoryTerm stepCode (.add (.successor index) gap) parameter))) := by
    simpa [context, lobLookupTerm, lobHistoryTerm, lobDropTerm,
      cantorLeftTerm, natSubTerm, Term.substitute, TermArgs.substitute,
      Term.shift_instantiate, atZero] using
      (provable_mp
        (provable_eq_context_rule context counter (.add (.successor index) gap))
        shape)
  exact provable_eq_trans changed (lobLookupTerm_of_gap stepCode index gap parameter)

end Kafes.Aritmetik
