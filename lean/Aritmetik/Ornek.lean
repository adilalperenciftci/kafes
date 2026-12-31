import Aritmetik.Saglamlik

namespace Kafes.Aritmetik

theorem numeral_substitute (value : Nat) (replacement : Nat → Term) :
    (numeral value).substitute replacement = numeral value := by
  induction value with
  | zero => rfl
  | succ value hypothesis =>
      simp only [numeral, Term.substitute, hypothesis]

theorem provable_mp {premise conclusion : Formula}
    (implication : Provable (.implies premise conclusion))
    (given : Provable premise) : Provable conclusion := by
  obtain ⟨first, firstChecked⟩ := implication
  obtain ⟨second, secondChecked⟩ := given
  refine ⟨.modusPonens first second, ?_⟩
  simp [Proof.conclusion, concludeImplication, firstChecked, secondChecked]

theorem addition_numerals (first second : Nat) :
    Provable (.equal (.add (numeral first) (numeral second))
      (numeral (first + second))) := by
  induction second with
  | zero =>
      refine ⟨Proof.fromAxiom (.additionZero (numeral first)), ?_⟩
      rfl
  | succ second hypothesis =>
      let leftTerm : Term := .add (numeral first) (numeral second)
      let resultTerm : Term := numeral (first + second)
      let target : Formula :=
        .equal (.add (numeral first) (.successor (numeral second)))
          (.successor resultTerm)
      let source : Formula :=
        .equal (.add (numeral first) (.successor (numeral second)))
          (.successor leftTerm)
      let body : Formula :=
        .equal (.add (numeral first) (.successor (numeral second)))
          (.successor (.bound 0))
      have congruence :
          Provable (.implies (.equal leftTerm resultTerm) (.implies source target)) := by
        refine ⟨.fromAxiom (.equalitySubstitution body leftTerm resultTerm), ?_⟩
        simp [Proof.conclusion, AxiomCode.formula, source, target, body,
          Formula.instantiate, Formula.substitute, Term.substitute,
          numeral_substitute, atZero]
      have next : Provable source := by
        exact ⟨.fromAxiom (.additionSuccessor (numeral first) (numeral second)), rfl⟩
      have result : Provable target :=
        provable_mp (provable_mp congruence hypothesis) next
      change Provable target
      exact result

theorem addition_two_three :
    Provable (.equal (.add (numeral 2) (numeral 3)) (numeral 5)) := by
  simpa only using addition_numerals 2 3

def additionProof (first : Nat) : Nat → Proof
  | 0 => .fromAxiom (.additionZero (numeral first))
  | second + 1 =>
      .modusPonens
        (.modusPonens
          (.fromAxiom (.equalitySubstitution
            (.equal (.add (numeral first) (.successor (numeral second)))
              (.successor (.bound 0)))
            (.add (numeral first) (numeral second)) (numeral (first + second))))
          (additionProof first second))
        (.fromAxiom (.additionSuccessor (numeral first) (numeral second)))

theorem additionProof_conclusion (first second : Nat) :
    (additionProof first second).conclusion =
      some (.equal (.add (numeral first) (numeral second))
        (numeral (first + second))) := by
  induction second with
  | zero => rfl
  | succ second hypothesis =>
      simp [additionProof, Proof.conclusion, AxiomCode.formula, hypothesis,
        concludeImplication, Formula.instantiate, Formula.substitute,
        Term.substitute, atZero, numeral_substitute, Nat.add_succ, numeral]

#print axioms addition_numerals
#print axioms additionProof_conclusion

end Kafes.Aritmetik
