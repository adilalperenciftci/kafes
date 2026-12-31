import Cekirdek.KucukK

/-! Löb's theorem for the proof system K extended with quotation and a provability symbol.
`box` is primitive. Its rules are axioms here, and `Truth` shows that they hold. -/

namespace Kafes.S3

open Kafes.S2

mutual
inductive Term where
  | var : Term
  | quote : Formula → Term
  | diag : Term → Term

inductive Formula where
  | sound : CheckerExpr → Formula
  | falsum : Formula
  | imp : Formula → Formula → Formula
  | box : Term → Formula
end

deriving instance DecidableEq for Term, Formula

/-- Alıntının içi kapalı veridir; yerine koyma oraya girmez. -/
def Term.subst (replacement : Term) : Term → Term
  | .var => replacement
  | .quote formula => .quote formula
  | .diag inner => .diag (Term.subst replacement inner)

def Formula.subst (replacement : Term) : Formula → Formula
  | .sound checker => .sound checker
  | .falsum => .falsum
  | .imp premise conclusion =>
      .imp (Formula.subst replacement premise) (Formula.subst replacement conclusion)
  | .box term => .box (Term.subst replacement term)

def Formula.selfApply (formula : Formula) : Formula :=
  formula.subst (.quote formula)

def Term.value : Term → Option Formula
  | .var => none
  | .quote formula => some formula
  | .diag inner => (Term.value inner).map Formula.selfApply

def Formula.Closed (formula : Formula) : Prop :=
  ∀ replacement, formula.subst replacement = formula

/-- `□⌜formula⌝` -/
def boxed (formula : Formula) : Formula := .box (.quote formula)

/-- `□⌜formula⌝ → formula` -/
def reflection (formula : Formula) : Formula := .imp (boxed formula) formula

inductive Proof where
  | weaken (first second : Formula)
  | distribute (first second third : Formula)
  | doubleNegation (formula : Formula)
  | modusPonens (implication premise : Proof)
  | checker (proof : KProof) (expression : CheckerExpr)
  | necessitation (inner : Proof)
  | boxDistribute (premise conclusion : Formula)
  | boxInternal (formula : Formula)
  | diagOut (formula : Formula)
  | diagIn (formula : Formula)

def applyImplication : Option Formula → Option Formula → Option Formula
  | some (.imp premise conclusion), some given =>
      if premise = given then some conclusion else none
  | _, _ => none

/-- Çalıştırılabilir ispat denetçisi. -/
def Proof.conclusion : Proof → Option Formula
  | .weaken first second => some (.imp first (.imp second first))
  | .distribute first second third =>
      some (.imp (.imp first (.imp second third))
        (.imp (.imp first second) (.imp first third)))
  | .doubleNegation formula =>
      some (.imp (.imp (.imp formula .falsum) .falsum) formula)
  | .modusPonens implication premise =>
      applyImplication implication.conclusion premise.conclusion
  | .checker proof expression =>
      if K.check proof expression = true then some (.sound expression) else none
  | .necessitation inner => inner.conclusion.map boxed
  | .boxDistribute premise conclusion =>
      some (.imp (boxed (.imp premise conclusion))
        (.imp (boxed premise) (boxed conclusion)))
  | .boxInternal formula => some (.imp (boxed formula) (boxed (boxed formula)))
  | .diagOut formula =>
      some (.imp (.box (.diag (.quote formula))) (boxed formula.selfApply))
  | .diagIn formula =>
      some (.imp (boxed formula.selfApply) (.box (.diag (.quote formula))))

def Provable (formula : Formula) : Prop :=
  ∃ proof : Proof, proof.conclusion = some formula

/-- `box t`: `t`nin gösterdiği formülün bu sistemde gerçekten ispatı var. -/
def Truth (interpretation : CheckerExpr → Prop) : Formula → Prop
  | .sound checker => interpretation checker
  | .falsum => False
  | .imp premise conclusion =>
      Truth interpretation premise → Truth interpretation conclusion
  | .box term => ∃ formula, term.value = some formula ∧ Provable formula

theorem truth_boxed_iff (interpretation : CheckerExpr → Prop) (formula : Formula) :
    Truth interpretation (boxed formula) ↔ Provable formula := by
  constructor
  · rintro ⟨other, value, proof⟩
    have equal : formula = other := Option.some.inj value
    exact equal ▸ proof
  · intro proof
    exact ⟨formula, rfl, proof⟩

theorem mp {premise conclusion : Formula}
    (implication : Provable (.imp premise conclusion)) (given : Provable premise) :
    Provable conclusion := by
  obtain ⟨first, firstChecked⟩ := implication
  obtain ⟨second, secondChecked⟩ := given
  refine ⟨.modusPonens first second, ?_⟩
  simp [Proof.conclusion, firstChecked, secondChecked, applyImplication]

/-- HBL1 -/
theorem necessitation {formula : Formula} (given : Provable formula) :
    Provable (boxed formula) := by
  obtain ⟨proof, checked⟩ := given
  exact ⟨.necessitation proof, by simp [Proof.conclusion, checked]⟩

/-- HBL2 -/
theorem box_distribute (premise conclusion : Formula) :
    Provable (.imp (boxed (.imp premise conclusion))
      (.imp (boxed premise) (boxed conclusion))) :=
  ⟨.boxDistribute premise conclusion, rfl⟩

/-- HBL3 -/
theorem box_internal (formula : Formula) :
    Provable (.imp (boxed formula) (boxed (boxed formula))) :=
  ⟨.boxInternal formula, rfl⟩

theorem checker_provable (proof : KProof) (expression : CheckerExpr)
    (checked : K.check proof expression = true) : Provable (.sound expression) :=
  ⟨.checker proof expression, by simp [Proof.conclusion, checked]⟩

theorem truth_of_proof (interpretation : CheckerExpr → Prop)
    (respectsK : ∀ proof expression, K.check proof expression = true →
      interpretation expression) (proof : Proof) :
    ∀ formula, proof.conclusion = some formula → Truth interpretation formula := by
  induction proof with
  | weaken first second =>
      intro formula checked
      cases Option.some.inj checked
      exact fun firstTrue _ => firstTrue
  | distribute first second third =>
      intro formula checked
      cases Option.some.inj checked
      exact fun both one given => both given (one given)
  | doubleNegation inner =>
      intro formula checked
      cases Option.some.inj checked
      exact fun notNot => Classical.byContradiction notNot
  | modusPonens implication premise implicationTrue premiseTrue =>
      intro formula checked
      simp only [Proof.conclusion] at checked
      unfold applyImplication at checked
      split at checked
      · rename_i left right given leftEq rightEq
        split at checked
        · rename_i same
          cases Option.some.inj checked
          exact implicationTrue _ leftEq (same ▸ premiseTrue _ rightEq)
        · cases checked
      · cases checked
  | checker inner expression =>
      intro formula checked
      simp only [Proof.conclusion] at checked
      split at checked
      · rename_i accepted
        cases Option.some.inj checked
        exact respectsK inner expression accepted
      · cases checked
  | necessitation inner _ =>
      intro formula checked
      simp only [Proof.conclusion] at checked
      cases innerEq : inner.conclusion with
      | none => simp [innerEq] at checked
      | some found =>
          simp only [innerEq, Option.map_some] at checked
          cases Option.some.inj checked
          exact (truth_boxed_iff interpretation found).mpr ⟨inner, innerEq⟩
  | boxDistribute premise conclusion =>
      intro formula checked
      cases Option.some.inj checked
      intro implication given
      exact (truth_boxed_iff _ _).mpr
        (mp ((truth_boxed_iff _ _).mp implication) ((truth_boxed_iff _ _).mp given))
  | boxInternal inner =>
      intro formula checked
      cases Option.some.inj checked
      intro given
      exact (truth_boxed_iff _ _).mpr (necessitation ((truth_boxed_iff _ _).mp given))
  | diagOut inner =>
      intro formula checked
      cases Option.some.inj checked
      rintro ⟨found, value, proof⟩
      exact ⟨found, value, proof⟩
  | diagIn inner =>
      intro formula checked
      cases Option.some.inj checked
      rintro ⟨found, value, proof⟩
      exact ⟨found, value, proof⟩

theorem provable_true {formula : Formula} (given : Provable formula) :
    Truth CheckerSound formula := by
  obtain ⟨proof, checked⟩ := given
  exact truth_of_proof CheckerSound K.sound proof formula checked

theorem consistent : ¬ Provable .falsum := fun given => provable_true given

/-- Uzantı, K'nin denetçiler hakkında ispatladıklarına hiçbir şey eklemez. -/
theorem conservative (expression : CheckerExpr) :
    Provable (.sound expression) ↔ ∃ proof, K.check proof expression = true := by
  constructor
  · rintro ⟨proof, checked⟩
    exact truth_of_proof (fun candidate => ∃ inner, K.check inner candidate = true)
      (fun inner _ accepted => ⟨inner, accepted⟩) proof _ checked
  · rintro ⟨proof, checked⟩
    exact checker_provable proof expression checked

def template (formula : Formula) : Formula :=
  .imp (.box (.diag .var)) formula

def fixedPoint (formula : Formula) : Formula := (template formula).selfApply

theorem fixedPoint_shape {formula : Formula} (closed : formula.Closed) :
    fixedPoint formula =
      .imp (.box (.diag (.quote (template formula)))) formula := by
  show Formula.imp _ (formula.subst _) = _
  rw [closed]
  rfl

theorem compose {first middle last : Formula}
    (one : Provable (.imp first middle)) (two : Provable (.imp middle last)) :
    Provable (.imp first last) :=
  mp (mp ⟨.distribute first middle last, rfl⟩ (mp ⟨.weaken _ first, rfl⟩ two)) one

theorem underPremise {premise middle conclusion : Formula}
    (one : Provable (.imp premise middle))
    (two : Provable (.imp premise (.imp middle conclusion))) :
    Provable (.imp premise conclusion) :=
  mp (mp ⟨.distribute premise middle conclusion, rfl⟩ two) one

theorem precompose {first middle : Formula} (last : Formula)
    (one : Provable (.imp first middle)) :
    Provable (.imp (.imp middle last) (.imp first last)) :=
  underPremise (mp ⟨.weaken _ (.imp middle last), rfl⟩ one)
    (compose ⟨.weaken (.imp middle last) first, rfl⟩
      ⟨.distribute first middle last, rfl⟩)

theorem diagonal_forward {formula : Formula} (closed : formula.Closed) :
    Provable (.imp (fixedPoint formula)
      (.imp (boxed (fixedPoint formula)) formula)) := by
  have step := precompose formula
    (⟨.diagIn (template formula), rfl⟩ : Provable
      (.imp (boxed (fixedPoint formula)) (.box (.diag (.quote (template formula))))))
  rw [← fixedPoint_shape closed] at step
  exact step

theorem diagonal_backward {formula : Formula} (closed : formula.Closed) :
    Provable (.imp (.imp (boxed (fixedPoint formula)) formula)
      (fixedPoint formula)) := by
  have step := precompose formula
    (⟨.diagOut (template formula), rfl⟩ : Provable
      (.imp (.box (.diag (.quote (template formula)))) (boxed (fixedPoint formula))))
  rw [← fixedPoint_shape closed] at step
  exact step

theorem boxedImplication {premise conclusion : Formula}
    (given : Provable (.imp premise conclusion)) :
    Provable (.imp (boxed premise) (boxed conclusion)) :=
  mp (box_distribute premise conclusion) (necessitation given)

theorem lob {formula : Formula} (closed : formula.Closed) :
    Provable (.imp (boxed (reflection formula)) (boxed formula)) := by
  have boxedToBoxed : Provable
      (.imp (boxed (fixedPoint formula)) (boxed formula)) :=
    underPremise (box_internal (fixedPoint formula))
      (compose (boxedImplication (diagonal_forward closed))
        (box_distribute (boxed (fixedPoint formula)) formula))
  have reflectionToFixed : Provable (.imp (reflection formula) (fixedPoint formula)) :=
    compose (precompose formula boxedToBoxed) (diagonal_backward closed)
  exact compose (boxedImplication reflectionToFixed) boxedToBoxed

theorem reflection_iff {formula : Formula} (closed : formula.Closed) :
    Provable (reflection formula) ↔ Provable formula := by
  constructor
  · intro given
    exact mp given (mp (lob closed) (necessitation given))
  · intro given
    exact mp ⟨.weaken formula (boxed formula), rfl⟩ given

/-- Sistemin kendi tutarlılığı: `□⌜⊥⌝ → ⊥`. -/
def consistencyStatement : Formula := reflection .falsum

/-- Doğrudur, ama sistem onu ne ispatlayabilir ne çürütebilir. -/
theorem consistency_true_but_undecided :
    Truth CheckerSound consistencyStatement ∧
      ¬ Provable consistencyStatement ∧
      ¬ Provable (.imp consistencyStatement .falsum) := by
  have holds : Truth CheckerSound consistencyStatement := fun given =>
    consistent ((truth_boxed_iff _ _).mp given)
  refine ⟨holds, ?_, fun refuted => provable_true refuted holds⟩
  intro given
  exact consistent ((reflection_iff (fun _ => rfl)).mp given)

/-- Yeni denetçiyi yalnız bu sistemdeki bir ispatla kabul eden kapı. -/
def trustGate (proof : Proof) (expression : CheckerExpr) : Bool :=
  decide (proof.conclusion = some (.sound expression))

theorem trustGate_sound (proof : Proof) (expression : CheckerExpr)
    (accepted : trustGate proof expression = true) : CheckerSound expression :=
  provable_true ⟨proof, of_decide_eq_true accepted⟩

theorem self_trust_true (expression : CheckerExpr) :
    Truth CheckerSound (reflection (.sound expression)) := fun given =>
  provable_true ((truth_boxed_iff _ _).mp given)

/-- Sistem bir denetçiye güvenebileceğini ancak K onu ispatlıyorsa ispatlar. -/
theorem self_trust_iff (expression : CheckerExpr) :
    Provable (reflection (.sound expression)) ↔
      ∃ proof, K.check proof expression = true :=
  (reflection_iff (fun _ => rfl)).trans (conservative expression)

theorem no_uniform_self_trust :
    (∀ expression, Truth CheckerSound (reflection (.sound expression))) ∧
      ¬ ∀ expression, Provable (reflection (.sound expression)) := by
  refine ⟨self_trust_true, fun all => ?_⟩
  obtain ⟨proof, checked⟩ := (self_trust_iff .bridge).mp (all .bridge)
  exact bridge_only_unsound (K.sound proof .bridge checked)

example : trustGate (.checker .basic basicChecker) basicChecker = true := by decide
example : trustGate (.checker .basic .always) .always = false := by decide
example : trustGate (.checker .rebuildFull .rebuildFull) .rebuildFull = true := by decide

#print axioms provable_true
#print axioms consistent
#print axioms conservative
#print axioms diagonal_forward
#print axioms diagonal_backward
#print axioms lob
#print axioms reflection_iff
#print axioms consistency_true_but_undecided
#print axioms trustGate_sound
#print axioms self_trust_iff
#print axioms no_uniform_self_trust

end Kafes.S3
