import Lean.Elab.Tactic.Omega
import Aritmetik.Sozdizimi

namespace Kafes.Aritmetik

def compactNumeral (number : Nat) : Term :=
  if number = 0 then .zero
  else if number = 1 then .successor .zero
  else .add (.multiply (numeral 2) (compactNumeral (number / 2)))
    (if number % 2 = 0 then .zero else .successor .zero)
termination_by number
decreasing_by omega

theorem compactNumeral_value (number : Nat) (environment : Nat → Nat) :
    (compactNumeral number).value environment = number := by
  induction number using Nat.strongRecOn with
  | ind number hypothesis =>
      by_cases zero : number = 0
      · subst zero
        simp [compactNumeral, Term.value]
      by_cases one : number = 1
      · subst one
        simp [compactNumeral, Term.value]
      have smaller : number / 2 < number := by omega
      have numeralTwo : (numeral 2).value environment = 2 := rfl
      rw [compactNumeral]
      simp only [if_neg zero, if_neg one, Term.value,
        hypothesis (number / 2) smaller, numeralTwo]
      by_cases even : number % 2 = 0
      · simp only [even, ↓reduceIte, Term.value]
        omega
      · simp only [if_neg even, Term.value]
        omega

theorem compactNumeral_substitute (number : Nat) (replacement : Nat → Term) :
    (compactNumeral number).substitute replacement = compactNumeral number := by
  induction number using Nat.strongRecOn with
  | ind number hypothesis =>
      by_cases zero : number = 0
      · subst zero
        simp [compactNumeral, Term.substitute]
      by_cases one : number = 1
      · subst one
        simp [compactNumeral, Term.substitute]
      have smaller : number / 2 < number := by omega
      rw [compactNumeral]
      simp only [if_neg zero, if_neg one, Term.substitute,
        hypothesis (number / 2) smaller]
      split <;> rfl

#print axioms compactNumeral_value
#print axioms compactNumeral_substitute

end Kafes.Aritmetik
