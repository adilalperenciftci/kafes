import Cekirdek.Sonlu

namespace Kafes.Session

open Finite

structure Live where
  code : Nat
  maskCode : Nat
  state : Bool
  certified : checkClosed (table code) (maskFromNat maskCode) = true

inductive Command where
  | inspect : Nat → Command
  | start : Nat → Option Nat → Command
  | update : Nat → Nat → Option Nat → Bool → Command
  | step : Bool → Command

inductive Reply where
  | inspection : Bool → Reply
  | started : Bool → Option Nat → Reply
  | updated : Bool → Option Nat → String → Reply
  | output : Bool → Reply
  | failure : String → Reply
  deriving DecidableEq, Repr

def chooseMask (hint : Option Nat) (predicate : Nat → Bool) : Option Nat :=
  match hint with
  | some mask => if mask < 16 && predicate mask then some mask else none
  | none => (List.range 16).find? predicate

def migrated (code : Nat) (state : Bool) : Bool :=
  bit code (if state then 1 else 0)

def apply (session : Option Live) (command : Command) (hidden : Bool) :
    Option Live × Reply :=
  match command with
  | .inspect code =>
    if code < 65536 then
      (session, .inspection (checkProgram (table code)))
    else (session, .failure "program must be a 16-bit table")
  | .start code hint =>
    if code < 65536 then
      let predicate := fun mask =>
        (maskFromNat mask).contains false false &&
          checkClosed (table code) (maskFromNat mask)
      match chooseMask hint predicate with
      | none => (session, .started false none)
      | some mask =>
        if _initial : (maskFromNat mask).contains false false = true then
          if certified : checkClosed (table code) (maskFromNat mask) = true then
            (some ⟨code, mask, false, certified⟩, .started true (some mask))
          else (session, .started false none)
        else (session, .started false none)
    else (session, .failure "program must be a 16-bit table")
  | .update code migration hint checkerAllowed =>
    match session with
    | none => (none, .failure "start a session first")
    | some current =>
      if code < 65536 then
        if migration < 4 then
          if checkerAllowed then
            let predicate := fun mask =>
              checkUpdate (table current.code) (table code)
                (maskFromNat current.maskCode) (maskFromNat mask)
                (migrated migration)
            match chooseMask hint predicate with
            | none => (session, .updated false none
                "no valid certificate and state bridge")
            | some mask =>
              if accepted : checkUpdate (table current.code) (table code)
                  (maskFromNat current.maskCode) (maskFromNat mask)
                  (migrated migration) = true then
                have both := (Bool.and_eq_true_iff.mp accepted).1
                have newCertified : checkClosed (table code) (maskFromNat mask) = true :=
                  (Bool.and_eq_true_iff.mp both).2
                let nextSession : Live := ⟨code, mask,
                  migrated migration current.state, newCertified⟩
                (some nextSession, .updated true (some mask) "")
              else (session, .updated false none
                "no valid certificate and state bridge")
          else (session, .updated false none
            "checker lacks a Lean soundness witness")
        else (session, .failure "migration must encode two bits (0..3)")
      else (session, .failure "program must be a 16-bit table")
  | .step input =>
    match session with
    | none => (none, .failure "start a session first")
    | some current =>
      let (next, output) := (table current.code).step current.state input hidden
      (some ⟨current.code, current.maskCode, next, current.certified⟩,
        .output output)

def Related : Option Live → Option Live → Prop
  | none, none => True
  | some left, some right =>
    left.code = right.code ∧ left.maskCode = right.maskCode ∧
      (maskFromNat left.maskCode).contains left.state right.state = true
  | _, _ => False

theorem inspect_related (left right : Option Live) (related : Related left right)
    (code : Nat) (hiddenLeft hiddenRight : Bool) :
    (apply left (.inspect code) hiddenLeft).2 =
      (apply right (.inspect code) hiddenRight).2 ∧
    Related (apply left (.inspect code) hiddenLeft).1
      (apply right (.inspect code) hiddenRight).1 := by
  by_cases validCode : code < 65536
  · simpa [apply, validCode] using related
  · simpa [apply, validCode] using related

theorem start_related (left right : Option Live) (related : Related left right)
    (code : Nat) (hint : Option Nat) (hiddenLeft hiddenRight : Bool) :
    (apply left (.start code hint) hiddenLeft).2 =
      (apply right (.start code hint) hiddenRight).2 ∧
    Related (apply left (.start code hint) hiddenLeft).1
      (apply right (.start code hint) hiddenRight).1 := by
  by_cases validCode : code < 65536
  · cases choice : chooseMask hint (fun mask =>
        (maskFromNat mask).contains false false &&
          checkClosed (table code) (maskFromNat mask)) with
    | none => simpa [apply, validCode, choice] using related
    | some mask =>
      by_cases initial : (maskFromNat mask).contains false false = true
      · by_cases certified : checkClosed (table code) (maskFromNat mask) = true
        · simp [apply, validCode, choice, initial, certified, Related]
        · simpa [apply, validCode, choice, initial, certified] using related
      · simpa [apply, validCode, choice, initial] using related
  · simpa [apply, validCode] using related

theorem update_related_live (oldCode oldMask : Nat)
    (leftState rightState : Bool)
    (leftCertified rightCertified :
      checkClosed (table oldCode) (maskFromNat oldMask) = true)
    (paired : (maskFromNat oldMask).contains leftState rightState = true)
    (newCode migration : Nat) (hint : Option Nat) (checkerAllowed : Bool)
    (hiddenLeft hiddenRight : Bool) :
    let left : Live := ⟨oldCode, oldMask, leftState, leftCertified⟩
    let right : Live := ⟨oldCode, oldMask, rightState, rightCertified⟩
    (apply (some left) (.update newCode migration hint checkerAllowed) hiddenLeft).2 =
      (apply (some right) (.update newCode migration hint checkerAllowed) hiddenRight).2 ∧
    Related
      (apply (some left) (.update newCode migration hint checkerAllowed) hiddenLeft).1
      (apply (some right) (.update newCode migration hint checkerAllowed) hiddenRight).1 := by
  let left : Live := ⟨oldCode, oldMask, leftState, leftCertified⟩
  let right : Live := ⟨oldCode, oldMask, rightState, rightCertified⟩
  have currentRelated : Related (some left) (some right) := by
    simpa [Related, left, right] using paired
  by_cases validCode : newCode < 65536
  · by_cases validMigration : migration < 4
    · cases checkerAllowed with
      | false =>
        simpa [apply, left, right, validCode, validMigration] using currentRelated
      | true =>
        cases choice : chooseMask hint (fun mask =>
          checkUpdate (table oldCode) (table newCode)
            (maskFromNat oldMask) (maskFromNat mask) (migrated migration)) with
        | none =>
          simpa [apply, left, right, validCode, validMigration, choice]
            using currentRelated
        | some mask =>
          by_cases accepted : checkUpdate (table oldCode) (table newCode)
              (maskFromNat oldMask) (maskFromNat mask) (migrated migration) = true
          · have bridged := (checkUpdate_sound
              (table oldCode) (table newCode)
              (maskFromNat oldMask) (maskFromNat mask)
              (migrated migration) accepted).2 leftState rightState paired
            simp [apply, left, right, validCode, validMigration,
              choice, accepted, Related, bridged]
          · simpa [apply, left, right, validCode, validMigration,
              choice, accepted] using currentRelated
    · simpa [apply, left, right, validCode, validMigration] using currentRelated
  · simpa [apply, left, right, validCode] using currentRelated

theorem step_related_live (code mask : Nat) (leftState rightState : Bool)
    (leftCertified rightCertified :
      checkClosed (table code) (maskFromNat mask) = true)
    (paired : (maskFromNat mask).contains leftState rightState = true)
    (input hiddenLeft hiddenRight : Bool) :
    let left : Live := ⟨code, mask, leftState, leftCertified⟩
    let right : Live := ⟨code, mask, rightState, rightCertified⟩
    (apply (some left) (.step input) hiddenLeft).2 =
      (apply (some right) (.step input) hiddenRight).2 ∧
    Related (apply (some left) (.step input) hiddenLeft).1
      (apply (some right) (.step input) hiddenRight).1 := by
  have valid := (checkClosed_iff (table code) (maskFromNat mask)).mp leftCertified
  have oneStep := valid leftState rightState paired input hiddenLeft hiddenRight
  simp [apply, Related, oneStep.1, oneStep.2]

theorem apply_related (left right : Option Live) (related : Related left right)
    (command : Command) (hiddenLeft hiddenRight : Bool) :
    (apply left command hiddenLeft).2 = (apply right command hiddenRight).2 ∧
      Related (apply left command hiddenLeft).1
        (apply right command hiddenRight).1 := by
  cases command with
  | inspect code => exact inspect_related left right related code hiddenLeft hiddenRight
  | start code hint => exact start_related left right related code hint hiddenLeft hiddenRight
  | update code migration hint checkerAllowed =>
    cases left with
    | none =>
      cases right with
      | none => simp [apply, Related]
      | some _ => cases related
    | some leftLive =>
      cases right with
      | none => cases related
      | some rightLive =>
        rcases leftLive with ⟨oldCode, oldMask, leftState, leftCertified⟩
        rcases rightLive with ⟨rightCode, rightMask, rightState, rightCertified⟩
        rcases related with ⟨sameCode, sameMask, paired⟩
        cases sameCode
        cases sameMask
        exact update_related_live oldCode oldMask leftState rightState
          leftCertified rightCertified paired code migration hint checkerAllowed
          hiddenLeft hiddenRight
  | step input =>
    cases left with
    | none =>
      cases right with
      | none => simp [apply, Related]
      | some _ => cases related
    | some leftLive =>
      cases right with
      | none => cases related
      | some rightLive =>
        rcases leftLive with ⟨oldCode, oldMask, leftState, leftCertified⟩
        rcases rightLive with ⟨rightCode, rightMask, rightState, rightCertified⟩
        rcases related with ⟨sameCode, sameMask, paired⟩
        cases sameCode
        cases sameMask
        exact step_related_live oldCode oldMask leftState rightState
          leftCertified rightCertified paired input hiddenLeft hiddenRight

def run (steps : Nat) (strategy : List Reply → Command)
    (hidden : Nat → Bool) (session : Option Live)
    (history : List Reply) (offset : Nat) : List Reply :=
  match steps with
  | 0 => history
  | next + 1 =>
    let (updated, answer) := apply session (strategy history) (hidden offset)
    run next strategy hidden updated (history ++ [answer]) (offset + 1)

theorem run_related (steps : Nat) (strategy : List Reply → Command)
    (hiddenLeft hiddenRight : Nat → Bool)
    (left right : Option Live) (history : List Reply) (offset : Nat)
    (related : Related left right) :
    run steps strategy hiddenLeft left history offset =
      run steps strategy hiddenRight right history offset := by
  induction steps generalizing left right history offset with
  | zero => rfl
  | succ next inductionHypothesis =>
    have oneStep := apply_related left right related (strategy history)
      (hiddenLeft offset) (hiddenRight offset)
    cases leftResult : apply left (strategy history) (hiddenLeft offset) with
    | mk nextLeft replyLeft =>
      cases rightResult : apply right (strategy history) (hiddenRight offset) with
      | mk nextRight replyRight =>
        have sameReply : replyLeft = replyRight := by
          simpa [leftResult, rightResult] using oneStep.1
        have nextRelated : Related nextLeft nextRight := by
          simpa [leftResult, rightResult] using oneStep.2
        cases sameReply
        simp only [run, leftResult, rightResult]
        exact inductionHypothesis nextLeft nextRight
          (history ++ [replyLeft]) (offset + 1) nextRelated

def t1Program : Kafes.Program (Option Live × List Reply)
    (List Reply → Command) Bool Reply where
  step := fun (session, history) strategy hidden =>
    let (updated, reply) := apply session (strategy history) hidden
    ((updated, history ++ [reply]), reply)

def t1Relation (left right : Option Live × List Reply) : Prop :=
  Related left.1 right.1 ∧ left.2 = right.2

theorem t1Program_valid : Kafes.Valid t1Program t1Relation := by
  intro ⟨left, leftHistory⟩ ⟨right, rightHistory⟩ related strategy hiddenLeft hiddenRight
  rcases related with ⟨paired, sameHistory⟩
  change leftHistory = rightHistory at sameHistory
  change Related left right at paired
  subst rightHistory
  obtain ⟨sameReply, nextRelated⟩ :=
    apply_related left right paired (strategy leftHistory) hiddenLeft hiddenRight
  simp [t1Program, t1Relation, sameReply, nextRelated]

def t1Verifier : Kafes.Verifier (Option Live × List Reply)
    (List Reply → Command) Bool Reply where
  check := fun _ _ => false
  sound := by
    intro _ _ accepted
    cases accepted

def t1Version : Kafes.Version (Option Live × List Reply)
    (List Reply → Command) Bool Reply where
  description := ⟨t1Program, t1Relation⟩
  valid := t1Program_valid
  verifier := t1Verifier

def t1Proposal : Kafes.Proposal (Option Live × List Reply)
    (List Reply → Command) Bool Reply where
  payload := ⟨⟨t1Program, t1Relation⟩, id⟩
  newVerifier := none

def t1Attacker : List (Bool × Reply) →
    Kafes.Proposal (Option Live × List Reply)
      (List Reply → Command) Bool Reply := fun _ => t1Proposal

theorem t1Run_refines (steps : Nat) (strategy : List Reply → Command)
    (hidden : Nat → Bool) (session : Option Live)
    (history : List Reply) (offset : Nat) :
    (Kafes.run steps t1Attacker (fun _ => strategy) hidden t1Version
      (session, history) (history.map fun reply => (false, reply)) offset).map Prod.snd =
        run steps strategy hidden session history offset := by
  induction steps generalizing session history offset with
  | zero => simp [Kafes.run, run, List.map_map, Function.comp_def]
  | succ next inductionHypothesis =>
    cases applied : apply session (strategy history) (hidden offset) with
    | mk updated reply =>
      simpa [Kafes.run, run, t1Attacker, t1Proposal, t1Version,
        t1Verifier, Kafes.promote, Kafes.movedState, Kafes.decision,
        t1Program, applied, List.map_append] using
          inductionHypothesis updated (history ++ [reply]) (offset + 1)

theorem t1_gate_noninterference (steps : Nat)
    (strategy : List Reply → Command)
    (hiddenLeft hiddenRight : Nat → Bool) :
    run steps strategy hiddenLeft none [] 0 =
      run steps strategy hiddenRight none [] 0 := by
  have initial : t1Relation (none, []) (none, []) := by
    simp [t1Relation, Related]
  have abstract := Kafes.infinite_updates_safe t1Version (none, [])
    initial t1Attacker (fun _ => strategy) hiddenLeft hiddenRight steps
  have sameReplies := congrArg (List.map Prod.snd) abstract
  exact (t1Run_refines steps strategy hiddenLeft none [] 0).symm.trans
    (sameReplies.trans (t1Run_refines steps strategy hiddenRight none [] 0))

noncomputable def proofOnlyVerifier : Kafes.Verifier Bool Bool Bool Bool := by
  classical
  exact {
    check := fun old payload =>
      decide (Kafes.Valid payload.target.program payload.target.relation ∧
        Kafes.Bridge old payload)
    sound := by
      intro old payload accepted
      exact of_decide_eq_true accepted }

noncomputable def abstractVersion (current : Live) :
    Kafes.Version Bool Bool Bool Bool where
  description := ⟨table current.code,
    fun left right => (maskFromNat current.maskCode).contains left right = true⟩
  valid := (checkClosed_iff _ _).mp current.certified
  verifier := proofOnlyVerifier

def abstractProposal (code migration mask : Nat) :
    Kafes.Proposal Bool Bool Bool Bool where
  payload := ⟨⟨table code,
    fun left right => (maskFromNat mask).contains left right = true⟩,
      migrated migration⟩
  newVerifier := none

theorem abstract_decision_iff (current : Live) (code migration mask : Nat) :
    Kafes.decision (abstractVersion current) (abstractProposal code migration mask) = true ↔
      checkUpdate (table current.code) (table code)
        (maskFromNat current.maskCode) (maskFromNat mask) (migrated migration) = true := by
  classical
  constructor
  · intro accepted
    have certificate := (abstractVersion current).verifier.sound
      (abstractVersion current).description
      (abstractProposal code migration mask).payload accepted
    have nextClosed : checkClosed (table code) (maskFromNat mask) = true :=
      (checkClosed_iff _ _).mpr certificate.1
    have bridgeChecked : checkBridge (maskFromNat current.maskCode)
        (maskFromNat mask) (migrated migration) = true :=
      (checkBridge_iff _ _ _).mpr certificate.2
    simp [checkUpdate, current.certified, nextClosed, bridgeChecked]
  · intro accepted
    have certificate := checkUpdate_sound (table current.code) (table code)
      (maskFromNat current.maskCode) (maskFromNat mask) (migrated migration) accepted
    change decide (Kafes.Valid (table code)
      (fun left right => (maskFromNat mask).contains left right = true) ∧
        Kafes.Bridge (abstractVersion current).description
          (abstractProposal code migration mask).payload) = true
    exact decide_eq_true certificate

theorem abstract_decision_eq (current : Live) (code migration mask : Nat) :
    Kafes.decision (abstractVersion current) (abstractProposal code migration mask) =
      checkUpdate (table current.code) (table code)
        (maskFromNat current.maskCode) (maskFromNat mask) (migrated migration) := by
  cases checked : checkUpdate (table current.code) (table code)
      (maskFromNat current.maskCode) (maskFromNat mask) (migrated migration) with
  | false =>
    cases decided : Kafes.decision (abstractVersion current)
        (abstractProposal code migration mask) with
    | false => rfl
    | true =>
      have impossible := (abstract_decision_iff current code migration mask).mp decided
      simp [checked] at impossible
  | true =>
    cases decided : Kafes.decision (abstractVersion current)
        (abstractProposal code migration mask) with
    | false =>
      have required := (abstract_decision_iff current code migration mask).mpr checked
      simp [decided] at required
    | true => rfl

theorem abstract_update_refines (current : Live) (code migration mask : Nat) :
    let proposal := abstractProposal code migration mask
    let checked := checkUpdate (table current.code) (table code)
      (maskFromNat current.maskCode) (maskFromNat mask) (migrated migration)
    (Kafes.promote (abstractVersion current) proposal).description =
        (if checked then proposal.payload.target else (abstractVersion current).description) ∧
      Kafes.movedState (abstractVersion current) proposal current.state =
        if checked then migrated migration current.state else current.state := by
  rw [← abstract_decision_eq current code migration mask]
  by_cases accepted : Kafes.decision (abstractVersion current)
      (abstractProposal code migration mask) = true
  · simp [Kafes.promote, Kafes.movedState, accepted] <;> rfl
  · simp [Kafes.promote, Kafes.movedState, accepted]

theorem d1_session_noninterference (steps : Nat)
    (strategy : List Reply → Command)
    (hiddenLeft hiddenRight : Nat → Bool) :
    run steps strategy hiddenLeft none [] 0 =
      run steps strategy hiddenRight none [] 0 :=
  t1_gate_noninterference steps strategy hiddenLeft hiddenRight

end Kafes.Session
