import Aritmetik.Ilkel

namespace Kafes.Aritmetik

def PRArgs.fromFn : (size : Nat) → (Fin size → PRCode) → PRArgs
  | 0, _ => .nil
  | size + 1, functions =>
      .cons (functions 0) (PRArgs.fromFn size (fun index => functions index.succ))

theorem PRArgs.fromFn_length (size : Nat) (functions : Fin size → PRCode) :
    (PRArgs.fromFn size functions).length = size := by
  induction size with
  | zero => rfl
  | succ size hypothesis =>
      simp only [PRArgs.fromFn, PRArgs.length, hypothesis]

theorem PRArgs.fromFn_wellFormed (arity size : Nat)
    (functions : Fin size → PRCode)
    (wellFormed : ∀ index, (functions index).WellFormed ∧
      (functions index).arity = arity) :
    (PRArgs.fromFn size functions).WellFormed arity := by
  induction size with
  | zero => trivial
  | succ size hypothesis =>
      exact ⟨(wellFormed 0).1, (wellFormed 0).2,
        hypothesis (fun index => functions index.succ)
          (fun index => wellFormed index.succ)⟩

theorem PRArgs.fromFn_eval (size : Nat) (functions : Fin size → PRCode)
    (arguments : List Nat) :
    (PRArgs.fromFn size functions).eval arguments =
      List.ofFn (fun index => (functions index).eval arguments) := by
  induction size with
  | zero => rfl
  | succ size hypothesis =>
      simp only [PRArgs.fromFn, PRArgs.eval, List.ofFn_succ,
        hypothesis (fun index => functions index.succ)]

theorem PRCode.from_primrec' {arity : Nat}
    {function : List.Vector Nat arity → Nat}
    (primitive : Nat.Primrec' function) :
    ∃ code : PRCode, code.WellFormed ∧ code.arity = arity ∧
      ∀ arguments : List.Vector Nat arity,
        code.eval arguments.toList = function arguments := by
  induction primitive with
  | zero =>
      refine ⟨.zero 0, trivial, rfl, ?_⟩
      intro arguments
      rfl
  | succ =>
      refine ⟨.successor, trivial, rfl, ?_⟩
      intro arguments
      simp [PRCode.eval, List.Vector.head]
  | get index =>
      refine ⟨.projection _ index.val, index.isLt, rfl, ?_⟩
      intro arguments
      simp [PRCode.eval, List.Vector.get_eq_get_toList]
  | comp functions outer inner outerHypothesis innerHypothesis =>
      classical
      obtain ⟨outerCode, outerWellFormed, outerArity, outerEval⟩ := outerHypothesis
      let functionsCode : Fin _ → PRCode :=
        fun index => Classical.choose (innerHypothesis index)
      have innerProperties (index) : (functionsCode index).WellFormed ∧
          (functionsCode index).arity = _ ∧
          ∀ arguments, (functionsCode index).eval arguments.toList =
            functions index arguments :=
        Classical.choose_spec (innerHypothesis index)
      let innerCodes := PRArgs.fromFn _ functionsCode
      refine ⟨.composition outerCode innerCodes _, ?_, rfl, ?_⟩
      · exact ⟨outerWellFormed,
          (PRArgs.fromFn_length _ functionsCode).trans outerArity.symm,
          PRArgs.fromFn_wellFormed _ _ functionsCode
            (fun index => ⟨(innerProperties index).1,
              (innerProperties index).2.1⟩)⟩
      · intro arguments
        change outerCode.eval (innerCodes.eval arguments.toList) =
          _
        rw [PRArgs.fromFn_eval]
        have same : (List.ofFn fun index =>
            (functionsCode index).eval arguments.toList) =
            (List.Vector.ofFn (fun index => functions index arguments)).toList := by
          rw [List.Vector.toList_ofFn]
          apply List.ofFn_inj.mpr
          funext index
          exact (innerProperties index).2.2 arguments
        rw [same]
        exact outerEval (List.Vector.ofFn (fun index => functions index arguments))
  | @prec number baseFunction stepFunction base step
      baseHypothesis stepHypothesis =>
      obtain ⟨baseCode, baseWellFormed, baseArity, baseEval⟩ := baseHypothesis
      obtain ⟨stepCode, stepWellFormed, stepArity, stepEval⟩ := stepHypothesis
      refine ⟨.recursion baseCode stepCode _,
        ⟨baseWellFormed, stepWellFormed, baseArity, stepArity⟩,
        rfl, ?_⟩
      intro arguments
      simp only [PRCode.eval]
      rw [← List.Vector.toList_tail arguments]
      have head : arguments.toList.head?.getD 0 = arguments.head := by
        rw [List.Vector.head?_toList]
        rfl
      rw [head]
      rw [baseEval arguments.tail]
      have same (index previous : Nat) :
          stepCode.eval (index :: previous :: arguments.tail.toList) =
            stepFunction (index ::ᵥ previous ::ᵥ arguments.tail) := by
        simpa only [List.Vector.toList_cons] using
          stepEval (index ::ᵥ previous ::ᵥ arguments.tail)
      simp only [same]

theorem PRCode.from_primrec_unary {function : Nat → Nat}
    (primitive : Primrec function) :
    ∃ code : PRCode, code.WellFormed ∧ code.arity = 1 ∧
      ∀ number, code.eval [number] = function number := by
  obtain ⟨code, wellFormed, arity, evaluates⟩ :=
    PRCode.from_primrec' (Nat.Primrec'.prim_iff₁.mpr primitive)
  refine ⟨code, wellFormed, arity, ?_⟩
  intro number
  simpa using evaluates (number ::ᵥ List.Vector.nil)

theorem PRCode.from_primrec_binary {function : Nat → Nat → Nat}
    (primitive : Primrec₂ function) :
    ∃ code : PRCode, code.WellFormed ∧ code.arity = 2 ∧
      ∀ first second, code.eval [first, second] = function first second := by
  obtain ⟨code, wellFormed, arity, evaluates⟩ :=
    PRCode.from_primrec' (Nat.Primrec'.prim_iff₂.mpr primitive)
  refine ⟨code, wellFormed, arity, ?_⟩
  intro first second
  simpa using evaluates (first ::ᵥ second ::ᵥ List.Vector.nil)

#print axioms PRCode.from_primrec'
#print axioms PRCode.from_primrec_binary

end Kafes.Aritmetik
