import Mathlib.Computability.Primrec.List
import Aritmetik.Sozdizimi

namespace Kafes.Aritmetik

mutual
theorem PRCode.eval_primrec (function : PRCode) : Primrec function.eval := by
  cases function with
  | zero arity =>
      exact (Primrec.const 0).of_eq (fun _ => rfl)
  | successor =>
      have head : Primrec (fun arguments : List Nat => arguments.head?.getD 0) :=
        Primrec.option_getD_default.comp Primrec.list_head?
      exact (Primrec.succ.comp head).of_eq (fun _ => rfl)
  | projection arity index =>
      have selected : Primrec (fun arguments : List Nat => arguments[index]?) :=
        Primrec.list_getElem?.comp Primrec.id (Primrec.const index)
      exact (Primrec.option_getD_default.comp selected).of_eq (fun _ => rfl)
  | composition outer inners arity =>
      exact (PRCode.eval_primrec outer).comp (PRArgs.eval_primrec inners)
  | recursion base step arity =>
      have head : Primrec (fun arguments : List Nat => arguments.head?.getD 0) :=
        Primrec.option_getD_default.comp Primrec.list_head?
      have initial : Primrec (fun arguments : List Nat =>
          base.eval arguments.tail) :=
        (PRCode.eval_primrec base).comp Primrec.list_tail
      have tailStep : Primrec₂
          (fun (arguments : List Nat) (state : Nat × Nat) =>
            state.2 :: arguments.tail) :=
        Primrec.list_cons.comp₂
          (Primrec.snd.comp₂ Primrec₂.right)
          (Primrec.list_tail.comp₂ Primrec₂.left)
      have argumentsStep : Primrec₂
          (fun (arguments : List Nat) (state : Nat × Nat) =>
            state.1 :: state.2 :: arguments.tail) :=
        Primrec.list_cons.comp₂
          (Primrec.fst.comp₂ Primrec₂.right) tailStep
      have successor : Primrec₂
          (fun (arguments : List Nat) (state : Nat × Nat) =>
            step.eval (state.1 :: state.2 :: arguments.tail)) :=
        (PRCode.eval_primrec step).comp₂ argumentsStep
      exact (Primrec.nat_rec' head initial successor).of_eq (fun _ => rfl)

theorem PRArgs.eval_primrec (inners : PRArgs) : Primrec inners.eval := by
  cases inners with
  | nil =>
      exact (Primrec.const ([] : List Nat)).of_eq (fun _ => rfl)
  | cons head tail =>
      exact (Primrec.list_cons.comp
        (PRCode.eval_primrec head) (PRArgs.eval_primrec tail)).of_eq (fun _ => rfl)
end

#print axioms PRCode.eval_primrec
#print axioms PRArgs.eval_primrec

end Kafes.Aritmetik
