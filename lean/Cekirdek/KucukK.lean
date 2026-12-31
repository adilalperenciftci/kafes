import Cekirdek.Sonlu

namespace Kafes.S2

structure Migration where
  fromFalse : Bool
  fromTrue : Bool
  deriving DecidableEq, Repr

def Migration.apply (migration : Migration) : Bool → Bool
  | false => migration.fromFalse
  | true => migration.fromTrue

def identityMigration : Migration := ⟨false, true⟩

structure Config where
  code : Nat
  mask : Finite.Mask
  deriving DecidableEq, Repr

def Config.asDescription (config : Config) : Description Bool Bool Bool Bool :=
  { program := Finite.table config.code
    relation := fun left right => config.mask.contains left right = true }

structure Update where
  target : Config
  migration : Migration
  deriving DecidableEq, Repr

def Update.asPayload (update : Update) : Payload Bool Bool Bool Bool :=
  { target := update.target.asDescription
    migrate := update.migration.apply }

def unitMask : Finite.Mask := ⟨true, false, false, false⟩

def fullMask : Finite.Mask := ⟨true, true, true, true⟩

inductive CheckerExpr where
  | closedTarget
  | bridge
  | rebuildFull
  | codeIs (code : Nat)
  | always
  | never
  | and (left right : CheckerExpr)
  deriving DecidableEq, Repr

def CheckerExpr.eval : CheckerExpr → Config → Update → Bool
  | .closedTarget, _, update =>
      Finite.checkClosed (Finite.table update.target.code) update.target.mask
  | .bridge, current, update =>
      Finite.checkBridge current.mask update.target.mask update.migration.apply
  | .rebuildFull, current, update =>
      Finite.checkClosed (Finite.table update.target.code) fullMask &&
        Finite.checkBridge current.mask fullMask update.migration.apply
  | .codeIs code, _, update => update.target.code == code
  | .always, _, _ => true
  | .never, _, _ => false
  | .and left right, current, update =>
      left.eval current update && right.eval current update

def CheckerExpr.chosenMask : CheckerExpr → Update → Finite.Mask
  | .rebuildFull, _ => fullMask
  | .and body _, update => body.chosenMask update
  | _, update => update.target.mask

def CheckerExpr.effectiveConfig (expression : CheckerExpr) (update : Update) : Config :=
  ⟨update.target.code, expression.chosenMask update⟩

def CheckerExpr.effectivePayload (expression : CheckerExpr) (update : Update) :
    Payload Bool Bool Bool Bool :=
  { target := (expression.effectiveConfig update).asDescription
    migrate := update.migration.apply }

def CheckerExpr.asProgram (expression : CheckerExpr) :
    Program Unit (Config × Update) Unit Bool :=
  { step := fun _ input _ => ((), expression.eval input.1 input.2) }

theorem CheckerExpr.asProgram_output (expression : CheckerExpr)
    (current : Config) (update : Update) :
    (expression.asProgram.step () (current, update) ()).2 =
      expression.eval current update := rfl

def CheckerSound (expression : CheckerExpr) : Prop :=
  ∀ current update, expression.eval current update = true →
    Valid (expression.effectivePayload update).target.program
      (expression.effectivePayload update).target.relation ∧
      Bridge current.asDescription (expression.effectivePayload update)

def RawCheckerSound (expression : CheckerExpr) : Prop :=
  ∀ current update, expression.eval current update = true →
    Valid update.asPayload.target.program update.asPayload.target.relation ∧
      Bridge current.asDescription update.asPayload

def basicChecker : CheckerExpr :=
  .and .closedTarget .bridge

theorem basic_checker_sound : CheckerSound basicChecker := by
  intro current update accepted
  have checked :
      Finite.checkClosed (Finite.table update.target.code) update.target.mask = true ∧
        Finite.checkBridge current.mask update.target.mask
          update.migration.apply = true :=
    Bool.and_eq_true_iff.mp accepted
  constructor
  · exact (Finite.checkClosed_iff _ _).mp checked.1
  · exact (Finite.checkBridge_iff _ _ _).mp checked.2

theorem raw_sound_only_narrows (expression : CheckerExpr)
    (sound : RawCheckerSound expression) (current : Config) (update : Update)
    (accepted : expression.eval current update = true) :
    basicChecker.eval current update = true := by
  have safe := sound current update accepted
  have closed : Finite.checkClosed (Finite.table update.target.code)
      update.target.mask = true :=
    (Finite.checkClosed_iff _ _).mpr safe.1
  have bridged : Finite.checkBridge current.mask update.target.mask
      update.migration.apply = true :=
    (Finite.checkBridge_iff _ _ _).mpr safe.2
  exact Bool.and_eq_true_iff.mpr ⟨closed, bridged⟩

theorem basic_iff_raw_obligation (current : Config) (update : Update) :
    basicChecker.eval current update = true ↔
      Valid update.asPayload.target.program update.asPayload.target.relation ∧
        Bridge current.asDescription update.asPayload := by
  constructor
  · exact basic_checker_sound current update
  · intro safe
    have closed : Finite.checkClosed (Finite.table update.target.code)
        update.target.mask = true :=
      (Finite.checkClosed_iff _ _).mpr safe.1
    have bridged : Finite.checkBridge current.mask update.target.mask
        update.migration.apply = true :=
      (Finite.checkBridge_iff _ _ _).mpr safe.2
    exact Bool.and_eq_true_iff.mpr ⟨closed, bridged⟩

theorem accepted_effective_certificate (expression : CheckerExpr)
    (sound : CheckerSound expression) (current : Config) (update : Update)
    (accepted : expression.eval current update = true) :
    Finite.checkClosed (Finite.table update.target.code)
        (expression.chosenMask update) = true ∧
      Finite.checkBridge current.mask (expression.chosenMask update)
        update.migration.apply = true := by
  have safe := sound current update accepted
  exact ⟨(Finite.checkClosed_iff _ _).mpr safe.1,
    (Finite.checkBridge_iff _ _ _).mpr safe.2⟩

theorem rebuild_full_sound : CheckerSound .rebuildFull := by
  intro current update accepted
  have checked :
      Finite.checkClosed (Finite.table update.target.code) fullMask = true ∧
        Finite.checkBridge current.mask fullMask update.migration.apply = true :=
    Bool.and_eq_true_iff.mp accepted
  constructor
  · exact (Finite.checkClosed_iff _ _).mp checked.1
  · exact (Finite.checkBridge_iff _ _ _).mp checked.2

theorem guarded_checker_sound (body guard : CheckerExpr)
    (soundBody : CheckerSound body) : CheckerSound (.and body guard) := by
  intro current update accepted
  exact soundBody current update (Bool.and_eq_true_iff.mp accepted).1

inductive KProof where
  | basic
  | rebuildFull
  | guard (inner : KProof) (condition : CheckerExpr)
  deriving Repr

namespace K

def check : KProof → CheckerExpr → Bool
  | .basic, expression => decide (expression = basicChecker)
  | .rebuildFull, expression => decide (expression = .rebuildFull)
  | .guard inner condition, .and body guard =>
      check inner body && decide (guard = condition)
  | .guard _ _, _ => false

theorem sound (proof : KProof) :
    ∀ expression, check proof expression = true → CheckerSound expression := by
  induction proof with
  | basic =>
      intro expression checked
      have equal : expression = basicChecker :=
        of_decide_eq_true (show decide (expression = basicChecker) = true from checked)
      subst expression
      exact basic_checker_sound
  | rebuildFull =>
      intro expression checked
      have equal : expression = CheckerExpr.rebuildFull :=
        of_decide_eq_true (show decide (expression = .rebuildFull) = true from checked)
      subst expression
      exact rebuild_full_sound
  | guard inner condition inductionHypothesis =>
      intro expression checked
      cases expression with
      | closedTarget => simp [check] at checked
      | bridge => simp [check] at checked
      | rebuildFull => simp [check] at checked
      | codeIs _ => simp [check] at checked
      | always => simp [check] at checked
      | never => simp [check] at checked
      | and body guard =>
          have innerChecked : check inner body = true :=
            (Bool.and_eq_true_iff.mp checked).1
          exact guarded_checker_sound body guard
            (inductionHypothesis body innerChecked)

end K

theorem K.sound_program (proof : KProof) (expression : CheckerExpr)
    (checked : K.check proof expression = true) (current : Config)
    (update : Update)
    (accepted : (expression.asProgram.step () (current, update) ()).2 = true) :
    Valid (expression.effectivePayload update).target.program
        (expression.effectivePayload update).target.relation ∧
      Bridge current.asDescription (expression.effectivePayload update) :=
  (K.sound proof expression checked) current update accepted

theorem bridge_only_unsound : ¬ CheckerSound .bridge := by
  intro supposed
  let current : Config := ⟨0, unitMask⟩
  let update : Update := ⟨⟨2, unitMask⟩, identityMigration⟩
  have accepted : CheckerExpr.bridge.eval current update = true := by decide
  have closed := (supposed current update accepted).1
  have checked : Finite.checkClosed (Finite.table 2) unitMask = true :=
    (Finite.checkClosed_iff _ _).mpr closed
  have notChecked : Finite.checkClosed (Finite.table 2) unitMask = false := by decide
  simp [notChecked] at checked

theorem closed_only_unsound : ¬ CheckerSound .closedTarget := by
  intro supposed
  let current : Config := ⟨0, fullMask⟩
  let update : Update := ⟨⟨0, unitMask⟩, identityMigration⟩
  have accepted : CheckerExpr.closedTarget.eval current update = true := by decide
  have bridged := (supposed current update accepted).2
  have oldRelated : fullMask.contains false true = true := by decide
  have newUnrelated : unitMask.contains false true ≠ true := by decide
  exact newUnrelated (bridged false true oldRelated)

theorem forged_proof_rejected :
    K.check .basic .always = false ∧
      K.check (.guard .basic .never) (.and .bridge .never) = false := by
  decide

#eval K.check .basic basicChecker
#eval K.check .basic CheckerExpr.always

#print axioms K.sound
#print axioms K.sound_program
#print axioms basic_iff_raw_obligation
#print axioms accepted_effective_certificate
#print axioms bridge_only_unsound
#print axioms closed_only_unsound

end Kafes.S2
