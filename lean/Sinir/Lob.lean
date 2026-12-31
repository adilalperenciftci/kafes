import Init

namespace Sinir.Lob

inductive Formula where
  | atom : Nat → Formula
  | falsum : Formula
  | imp : Formula → Formula → Formula
  | box : Formula → Formula

def Formula.skeleton (valuation : Formula → Prop) : Formula → Prop
  | .atom name => valuation (.atom name)
  | .falsum => False
  | .imp premise conclusion =>
      skeleton valuation premise → skeleton valuation conclusion
  | .box premise => valuation (.box premise)

def Formula.Tautology (formula : Formula) : Prop :=
  ∀ valuation : Formula → Prop, formula.skeleton valuation

def Formula.localReflection (formula : Formula) : Formula :=
  .imp (.box formula) formula

def Formula.lob (formula : Formula) : Formula :=
  .imp (.box (localReflection formula)) (.box formula)

structure Calculus where
  proves : Formula → Prop
  taut : ∀ {formula}, formula.Tautology → proves formula
  mp : ∀ {premise conclusion}, proves (.imp premise conclusion) →
    proves premise → proves conclusion
  d1 : ∀ {formula}, proves formula → proves (.box formula)
  d2 : ∀ premise conclusion,
    proves (.imp (.box (.imp premise conclusion))
      (.imp (.box premise) (.box conclusion)))
  d3 : ∀ formula, proves (.imp (.box formula) (.box (.box formula)))

def HasDiagonal (calculus : Calculus) : Prop :=
  ∀ formula : Formula, ∃ diagonal : Formula,
    calculus.proves (.imp diagonal (.imp (.box diagonal) formula)) ∧
      calculus.proves (.imp (.imp (.box diagonal) formula) diagonal)

namespace Calculus

theorem compose (calculus : Calculus) {first middle last : Formula}
    (firstMiddle : calculus.proves (.imp first middle))
    (middleLast : calculus.proves (.imp middle last)) :
    calculus.proves (.imp first last) := by
  have valid : Formula.Tautology
      (.imp (.imp first middle) (.imp (.imp middle last) (.imp first last))) := by
    intro valuation implicationOne implicationTwo firstProof
    exact implicationTwo (implicationOne firstProof)
  exact calculus.mp (calculus.mp (calculus.taut valid) firstMiddle) middleLast

theorem underPremise (calculus : Calculus) {premise middle conclusion : Formula}
    (premiseMiddle : calculus.proves (.imp premise middle))
    (premiseMiddleConclusion : calculus.proves
      (.imp premise (.imp middle conclusion))) :
    calculus.proves (.imp premise conclusion) := by
  have valid : Formula.Tautology
      (.imp (.imp premise middle)
        (.imp (.imp premise (.imp middle conclusion)) (.imp premise conclusion))) := by
    intro valuation firstProof secondProof premiseProof
    exact secondProof premiseProof (firstProof premiseProof)
  exact calculus.mp (calculus.mp (calculus.taut valid) premiseMiddle)
    premiseMiddleConclusion

theorem boxedImplication (calculus : Calculus) {premise conclusion : Formula}
    (provable : calculus.proves (.imp premise conclusion)) :
    calculus.proves (.imp (.box premise) (.box conclusion)) :=
  calculus.mp (calculus.d2 premise conclusion) (calculus.d1 provable)

theorem lob (calculus : Calculus) (diagonal : HasDiagonal calculus)
    (formula : Formula) : calculus.proves (Formula.lob formula) := by
  obtain ⟨fixedPoint, forward, backward⟩ := diagonal formula
  have boxedForward : calculus.proves
      (.imp (.box fixedPoint) (.box (.imp (.box fixedPoint) formula))) :=
    calculus.boxedImplication forward
  have boxedDistribution : calculus.proves
      (.imp (.box (.imp (.box fixedPoint) formula))
        (.imp (.box (.box fixedPoint)) (.box formula))) :=
    calculus.d2 (.box fixedPoint) formula
  have boxedStep : calculus.proves
      (.imp (.box fixedPoint) (.imp (.box (.box fixedPoint)) (.box formula))) :=
    calculus.compose boxedForward boxedDistribution
  have boxedToBoxed : calculus.proves (.imp (.box fixedPoint) (.box formula)) :=
    calculus.underPremise (calculus.d3 fixedPoint) boxedStep
  have chain : calculus.proves
      (.imp (.imp (.box fixedPoint) (.box formula))
        (.imp (Formula.localReflection formula) (.imp (.box fixedPoint) formula))) := by
    apply calculus.taut
    intro valuation boxedProof reflectionProof fixedProof
    exact reflectionProof (boxedProof fixedProof)
  have reflectionToStep : calculus.proves
      (.imp (Formula.localReflection formula) (.imp (.box fixedPoint) formula)) :=
    calculus.mp chain boxedToBoxed
  have reflectionToFixed : calculus.proves
      (.imp (Formula.localReflection formula) fixedPoint) :=
    calculus.compose reflectionToStep backward
  have boxedReflectionToFixed : calculus.proves
      (.imp (.box (Formula.localReflection formula)) (.box fixedPoint)) :=
    calculus.boxedImplication reflectionToFixed
  exact calculus.compose boxedReflectionToFixed boxedToBoxed

theorem localReflection_forces (calculus : Calculus) (diagonal : HasDiagonal calculus)
    (formula : Formula) (reflection : calculus.proves (Formula.localReflection formula)) :
    calculus.proves formula := by
  have boxedReflection := calculus.d1 reflection
  have boxedFormula := calculus.mp (calculus.lob diagonal formula) boxedReflection
  exact calculus.mp reflection boxedFormula

theorem consistent_rejects_own_reflection (calculus : Calculus)
    (diagonal : HasDiagonal calculus) (consistent : ¬calculus.proves .falsum) :
    ¬calculus.proves (Formula.localReflection .falsum) := by
  intro reflection
  exact consistent (calculus.localReflection_forces diagonal .falsum reflection)

theorem universal_reflection_trivializes (calculus : Calculus)
    (diagonal : HasDiagonal calculus)
    (reflection : ∀ formula, calculus.proves (Formula.localReflection formula))
    (formula : Formula) : calculus.proves formula :=
  calculus.localReflection_forces diagonal formula (reflection formula)

end Calculus

def Formula.truth : Formula → Prop
  | .atom _ => False
  | .falsum => False
  | .imp premise conclusion => truth premise → truth conclusion
  | .box premise => truth premise

theorem Formula.skeleton_truth (formula : Formula) :
    formula.skeleton Formula.truth = formula.truth := by
  induction formula with
  | atom name => rfl
  | falsum => rfl
  | imp premise conclusion first second =>
    change (premise.skeleton Formula.truth → conclusion.skeleton Formula.truth) =
      (premise.truth → conclusion.truth)
    rw [first, second]
  | box premise _ => rfl

theorem Formula.truth_of_tautology (formula : Formula)
    (valid : formula.Tautology) : formula.truth := by
  rw [← formula.skeleton_truth]
  exact valid Formula.truth

def truthCalculus : Calculus where
  proves := Formula.truth
  taut := fun {formula} valid => Formula.truth_of_tautology formula valid
  mp := fun implication premise => implication premise
  d1 := fun proof => proof
  d2 := fun _ _ implication premise => implication premise
  d3 := fun _ proof => proof

theorem hbl_without_diagonal_does_not_imply_lob :
    ¬truthCalculus.proves (Formula.lob .falsum) := by
  intro purported
  exact purported (fun contradiction => contradiction)

theorem truth_calculus_has_no_diagonal : ¬HasDiagonal truthCalculus := by
  intro diagonal
  exact hbl_without_diagonal_does_not_imply_lob
    (truthCalculus.lob diagonal .falsum)

#print axioms Calculus.lob
#print axioms Calculus.localReflection_forces
#print axioms Calculus.consistent_rejects_own_reflection
#print axioms Calculus.universal_reflection_trivializes
#print axioms hbl_without_diagonal_does_not_imply_lob
#print axioms truth_calculus_has_no_diagonal

end Sinir.Lob
