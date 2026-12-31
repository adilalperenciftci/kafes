import Cekirdek.Gecis
import Sinir.Karar

namespace Sinir.Kopru

open Nat.Partrec (Code)

def embed (program : Karar.Program) : Kafes.Program Nat Bool Bool Bool :=
  ⟨Karar.step program⟩

theorem embed_step (program : Karar.Program) (state : Nat) (low secret : Bool) :
    (embed program).step state low secret = Karar.step program state low secret := by
  rfl

theorem outputs_embed_eq_run (program : Karar.Program) (state : Nat)
    (inputs : List (Bool × Bool)) :
    Kafes.outputs (embed program) state inputs = Karar.run program state inputs := by
  induction inputs generalizing state with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨low, secret⟩
    simpa only [Kafes.outputs, Karar.run, embed, Kafes.Program.step] using
      congrArg (List.cons (Karar.step program state low secret).2)
        (ih (Karar.step program state low secret).1)

theorem trace_embed_eq_outputs (program : Karar.Program)
    (low secret : Nat → Bool) (length : Nat) :
    Karar.trace program low secret length =
      Kafes.outputs (embed program) 0
        ((List.range length).map fun time => (low time, secret time)) := by
  rw [Karar.trace_eq_run]
  exact (outputs_embed_eq_run program 0 _).symm

theorem safe_step_output_false (program : Karar.Program) (safe : Karar.Safe program)
    (state : Nat) (low secret : Bool) :
    (Karar.step program state low secret).2 = false := by
  cases program with
  | silent => rfl
  | probe code =>
    have noHalts : ¬(Code.eval code 0).Dom :=
      (Karar.probe_safe_iff code).mp safe
    have never : (Code.evaln state code 0).isSome = false := by
      cases hValue : (Code.evaln state code 0).isSome with
      | false => rfl
      | true =>
        exact (noHalts ((Karar.halts_iff_bounded code).mpr ⟨state, hValue⟩)).elim
    simp [Karar.step, never]

theorem safe_run_constant (program : Karar.Program) (safe : Karar.Safe program)
    (state : Nat) (inputs : List (Bool × Bool)) :
    Karar.run program state inputs = List.replicate inputs.length false := by
  induction inputs generalizing state with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨low, secret⟩
    simpa only [Karar.run, List.length_cons, List.replicate_succ,
      safe_step_output_false program safe state low secret] using
      congrArg (List.cons false) (ih (Karar.step program state low secret).1)

theorem safe_iff_observationally_equal (program : Karar.Program) :
    Karar.Safe program ↔ Kafes.ObservationallyEqual (embed program) 0 0 := by
  constructor
  · intro safe choices
    simp only [outputs_embed_eq_run, safe_run_constant program safe,
      Kafes.leftInputs, Kafes.rightInputs, List.length_map]
  · intro equal length low left right
    have aligned := equal
      ((List.range length).map fun time => (low time, left time, right time))
    simpa only [trace_embed_eq_outputs, Kafes.leftInputs, Kafes.rightInputs,
      List.map_map, Function.comp_def] using aligned

theorem safe_iff_certificate (program : Karar.Program) :
    Karar.Safe program ↔
      ∃ relation : Nat → Nat → Prop,
        Kafes.Valid (embed program) relation ∧ relation 0 0 := by
  constructor
  · intro safe
    exact ⟨Kafes.ObservationallyEqual (embed program),
      Kafes.observationally_equal_valid (embed program),
      (safe_iff_observationally_equal program).mp safe⟩
  · rintro ⟨relation, valid, start⟩
    exact (safe_iff_observationally_equal program).mpr
      (Kafes.valid_observationally_equal (embed program) relation valid 0 0 start)

theorem silent_embedded_certificate :
    ∃ relation : Nat → Nat → Prop,
      Kafes.Valid (embed .silent) relation ∧ relation 0 0 :=
  (safe_iff_certificate .silent).mp Karar.silent_safe

theorem probe_zero_no_certificate :
    ¬∃ relation : Nat → Nat → Prop,
      Kafes.Valid (embed (.probe Code.zero)) relation ∧ relation 0 0 := by
  intro certificate
  have safe := (safe_iff_certificate (.probe Code.zero)).mpr certificate
  have leak :
      Karar.trace (.probe Code.zero) (fun _ => false) (fun _ => true) 2 ≠
        Karar.trace (.probe Code.zero) (fun _ => false) (fun _ => false) 2 := by
    simp [Karar.trace, Karar.traceFrom, Karar.step, Code.evaln, List.range'_succ]
  exact leak (safe 2 (fun _ => false) (fun _ => true) (fun _ => false))

theorem probe_certificate_iff_nonhalting (code : Code) :
    (∃ relation : Nat → Nat → Prop,
      Kafes.Valid (embed (.probe code)) relation ∧ relation 0 0) ↔
      ¬(Code.eval code 0).Dom :=
  (safe_iff_certificate (.probe code)).symm.trans (Karar.probe_safe_iff code)

theorem no_total_exact_embedded_checker :
    ¬∃ checker : Karar.Program → Bool,
      Computable checker ∧ ∀ program,
        (checker program : Prop) ↔
          ∃ relation : Nat → Nat → Prop,
            Kafes.Valid (embed program) relation ∧ relation 0 0 := by
  rintro ⟨checker, computableChecker, correct⟩
  apply Karar.no_total_exact_checker
  refine ⟨checker, computableChecker, ?_⟩
  intro program
  exact (correct program).trans (safe_iff_certificate program).symm

#print axioms outputs_embed_eq_run
#print axioms safe_iff_certificate
#print axioms probe_zero_no_certificate
#print axioms probe_certificate_iff_nonhalting
#print axioms no_total_exact_embedded_checker

end Sinir.Kopru
