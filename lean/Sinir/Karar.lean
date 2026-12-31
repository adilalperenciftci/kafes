import Mathlib.Computability.Halting

namespace Sinir.Karar

open Nat.Partrec (Code)
open Nat.Partrec.Code

inductive Program where
  | silent : Program
  | probe : Code → Program

def programEncoding : Program ≃ Option Code where
  toFun
    | .silent => none
    | .probe code => some code
  invFun
    | none => .silent
    | some code => .probe code
  left_inv := by intro program; cases program <;> rfl
  right_inv := by intro code; cases code <;> rfl

instance : Primcodable Program := Primcodable.ofEquiv (Option Code) programEncoding

theorem probe_primrec : Primrec Program.probe := by
  apply (Primrec.of_equiv_iff programEncoding).mp
  simpa [programEncoding] using (Primrec.option_some (α := Code))

theorem bounded_primrec :
    Primrec (fun input : (Nat × Code) × Nat =>
      (Code.evaln input.1.1 input.1.2 input.2).isSome) :=
  Primrec.option_isSome.comp Code.primrec_evaln

def step (program : Program) (state : Nat) (_low secret : Bool) : Nat × Bool :=
  (state + 1, match program with
    | .silent => false
    | .probe code => if (Code.evaln state code 0).isSome then secret else false)

def run (program : Program) (state : Nat) : List (Bool × Bool) → List Bool
  | [] => []
  | (low, secret) :: inputs =>
      let result := step program state low secret
      result.2 :: run program result.1 inputs

def traceFrom (program : Program) (state : Nat)
    (low secret : Nat → Bool) (length : Nat) : List Bool :=
  (List.range' state length).map fun time =>
    (step program time (low time) (secret time)).2

def trace (program : Program) (low secret : Nat → Bool) (length : Nat) : List Bool :=
  traceFrom program 0 low secret length

def Safe (program : Program) : Prop :=
  ∀ (length : Nat) (low left right : Nat → Bool),
    trace program low left length = trace program low right length

theorem step_state (program : Program) (state : Nat) (low secret : Bool) :
    (step program state low secret).1 = state + 1 := by
  cases program <;> rfl

theorem run_range (program : Program) (state : Nat)
    (low secret : Nat → Bool) (length : Nat) :
    run program state ((List.range' state length).map fun time => (low time, secret time)) =
      traceFrom program state low secret length := by
  induction length generalizing state with
  | zero => rfl
  | succ length ih =>
    simp [traceFrom, run, List.range'_succ, step_state, ih]

theorem trace_eq_run (program : Program) (low secret : Nat → Bool) (length : Nat) :
    trace program low secret length =
      run program 0 ((List.range length).map fun time => (low time, secret time)) := by
  simpa [trace, List.range_eq_range'] using (run_range program 0 low secret length).symm

theorem halts_iff_bounded (code : Code) :
    (Code.eval code 0).Dom ↔ ∃ fuel, (Code.evaln fuel code 0).isSome = true := by
  constructor
  · intro halts
    obtain ⟨output, hOutput⟩ := Part.dom_iff_mem.mp halts
    obtain ⟨fuel, hFuel⟩ := Code.evaln_complete.mp hOutput
    refine ⟨fuel, ?_⟩
    cases hValue : Code.evaln fuel code 0 with
    | none => simp [hValue] at hFuel
    | some value => simp
  · rintro ⟨fuel, hFuel⟩
    cases hValue : Code.evaln fuel code 0 with
    | none => simp [hValue] at hFuel
    | some value =>
      apply Part.dom_iff_mem.mpr
      have hMember : value ∈ Code.evaln fuel code 0 := by simp [hValue]
      exact ⟨value, Code.evaln_sound hMember⟩

theorem silent_safe : Safe .silent := by
  intro length low left right
  rfl

theorem probe_safe_iff (code : Code) :
    Safe (.probe code) ↔ ¬(Code.eval code 0).Dom := by
  constructor
  · intro safe halts
    obtain ⟨fuel, hFuel⟩ := (halts_iff_bounded code).mp halts
    have hTrace := safe (fuel + 1) (fun _ => false) (fun _ => true) (fun _ => false)
    have hAt := congrArg (fun outputs : List Bool => outputs[fuel]?) hTrace
    have hIndex : fuel < fuel + 1 := Nat.lt_succ_self fuel
    simp [trace, traceFrom, step, hFuel] at hAt
  · intro noHalts length low left right
    have hNever (fuel : Nat) : (Code.evaln fuel code 0).isSome = false := by
      cases hValue : Code.evaln fuel code 0 with
      | none => rfl
      | some value =>
        have hMember : value ∈ Code.evaln fuel code 0 := by simp [hValue]
        have hHalt : (Code.eval code 0).Dom :=
          Part.dom_iff_mem.mpr ⟨value, Code.evaln_sound hMember⟩
        exact (noHalts hHalt).elim
    unfold trace traceFrom
    apply List.map_congr_left
    intro fuel hFuel
    simp [step, hNever]

theorem not_computable_safe : ¬ComputablePred Safe := by
  intro safeComputable
  obtain ⟨safeDecidable, computableDecision⟩ := safeComputable
  have probeComputable : ComputablePred (fun code : Code => Safe (.probe code)) :=
    ⟨(fun code => safeDecidable (.probe code)), computableDecision.comp probe_primrec.to_comp⟩
  have nonhaltingComputable : ComputablePred (fun code : Code => ¬(Code.eval code 0).Dom) :=
    probeComputable.of_eq (fun code => probe_safe_iff code)
  have haltingComputable : ComputablePred (fun code : Code => (Code.eval code 0).Dom) :=
    nonhaltingComputable.not.of_eq (by intro code; classical simp)
  exact ComputablePred.halting_problem 0 haltingComputable

theorem no_total_exact_checker :
    ¬∃ checker : Program → Bool,
      Computable checker ∧ ∀ program, (checker program : Prop) ↔ Safe program := by
  rintro ⟨checker, computableChecker, correct⟩
  apply not_computable_safe
  apply ComputablePred.computable_iff.mpr
  refine ⟨checker, computableChecker, ?_⟩
  funext program
  exact propext (correct program).symm

example (low left right : Nat → Bool) :
    trace (.probe Code.zero) low left 1 = trace (.probe Code.zero) low right 1 := by
  simp [trace, traceFrom, step, Code.evaln, List.range'_succ]

example :
    trace (.probe Code.zero) (fun _ => false) (fun _ => true) 2 ≠
      trace (.probe Code.zero) (fun _ => false) (fun _ => false) 2 := by
  simp [trace, traceFrom, step, Code.evaln, List.range'_succ]

#print axioms probe_safe_iff
#print axioms not_computable_safe
#print axioms no_total_exact_checker

end Sinir.Karar
