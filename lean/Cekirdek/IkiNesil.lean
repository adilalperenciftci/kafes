import Cekirdek.KucukK

namespace Kafes.S2

structure Candidate where
  payload : Update
  newChecker : Option (CheckerExpr × KProof)

def checkCertificate (candidate : Candidate) : Bool :=
  match candidate.newChecker with
  | none => true
  | some (expression, proof) => K.check proof expression

structure CertifiedChecker where
  expression : CheckerExpr
  proof : KProof
  checked : K.check proof expression = true

theorem CertifiedChecker.sound (checker : CertifiedChecker) :
    CheckerSound checker.expression :=
  K.sound checker.proof checker.expression checker.checked

def installChecker (current : CertifiedChecker) (candidate : Candidate)
    (accepted : checkCertificate candidate = true) : CertifiedChecker :=
  match found : candidate.newChecker with
  | none => current
  | some (expression, proof) =>
      ⟨expression, proof, by simpa [checkCertificate, found] using accepted⟩

structure Version where
  config : Config
  verifier : CertifiedChecker
  valid : Valid config.asDescription.program config.asDescription.relation

def decideUpdate (version : Version) (candidate : Candidate) : Bool :=
  (version.verifier.expression.asProgram.step ()
    (version.config, candidate.payload) ()).2 && checkCertificate candidate

theorem accepted_safe (version : Version) (candidate : Candidate)
    (accepted : decideUpdate version candidate = true) :
    Valid (version.verifier.expression.effectivePayload candidate.payload).target.program
        (version.verifier.expression.effectivePayload candidate.payload).target.relation ∧
      Bridge version.config.asDescription
        (version.verifier.expression.effectivePayload candidate.payload) :=
  K.sound_program version.verifier.proof version.verifier.expression
    version.verifier.checked version.config candidate.payload
    (Bool.and_eq_true_iff.mp accepted).1

def promoteVersion (version : Version) (candidate : Candidate) : Version :=
  if accepted : decideUpdate version candidate = true then
    { config := version.verifier.expression.effectiveConfig candidate.payload
      verifier := installChecker version.verifier candidate
        (Bool.and_eq_true_iff.mp accepted).2
      valid := (accepted_safe version candidate accepted).1 }
  else version

def moveState (version : Version) (candidate : Candidate) (state : Bool) : Bool :=
  if decideUpdate version candidate then candidate.payload.migration.apply state else state

theorem rejected_unchanged (version : Version) (candidate : Candidate)
    (rejected : decideUpdate version candidate = false) :
    promoteVersion version candidate = version ∧
      ∀ state, moveState version candidate state = state := by
  constructor
  · simp [promoteVersion, rejected]
  · intro state
    simp [moveState, rejected]

theorem promote_related (version : Version) (candidate : Candidate)
    (left right : Bool)
    (related : version.config.asDescription.relation left right) :
    (promoteVersion version candidate).config.asDescription.relation
      (moveState version candidate left) (moveState version candidate right) := by
  by_cases accepted : decideUpdate version candidate = true
  · have bridged := (accepted_safe version candidate accepted).2
    simpa [promoteVersion, moveState, accepted, CheckerExpr.effectivePayload] using
      bridged left right related
  · simpa [promoteVersion, moveState, accepted] using related

def play (version : Version) (state : Bool) (candidate : Candidate)
    (input secret : Bool) : Version × Bool × (Bool × Bool) :=
  let updated := promoteVersion version candidate
  let migrated := moveState version candidate state
  let (nextState, output) := updated.config.asDescription.program.step
    migrated input secret
  (updated, nextState, (decideUpdate version candidate, output))

def run (steps : Nat) (attacker : List (Bool × Bool) → Candidate)
    (publicInput secretInput : Nat → Bool) (version : Version) (state : Bool)
    (history : List (Bool × Bool)) (offset : Nat) : List (Bool × Bool) :=
  match steps with
  | 0 => history
  | next + 1 =>
      let candidate := attacker history
      let updated := promoteVersion version candidate
      let migrated := moveState version candidate state
      let result := updated.config.asDescription.program.step migrated
        (publicInput offset) (secretInput offset)
      run next attacker publicInput secretInput updated result.1
        (history ++ [(decideUpdate version candidate, result.2)]) (offset + 1)

theorem run_noninterference (steps : Nat)
    (attacker : List (Bool × Bool) → Candidate)
    (publicInput leftSecret rightSecret : Nat → Bool)
    (version : Version) (left right : Bool)
    (history : List (Bool × Bool)) (offset : Nat)
    (related : version.config.asDescription.relation left right) :
    run steps attacker publicInput leftSecret version left history offset =
      run steps attacker publicInput rightSecret version right history offset := by
  induction steps generalizing version left right history offset with
  | zero => rfl
  | succ next inductionHypothesis =>
      let candidate := attacker history
      let updated := promoteVersion version candidate
      let migratedLeft := moveState version candidate left
      let migratedRight := moveState version candidate right
      have moved :
          updated.config.asDescription.relation migratedLeft migratedRight :=
        promote_related version candidate left right related
      have outputAndStates := updated.valid migratedLeft migratedRight moved
        (publicInput offset) (leftSecret offset) (rightSecret offset)
      have sameOutput := outputAndStates.1
      have nextRelated := outputAndStates.2
      change run next attacker publicInput leftSecret updated
          (updated.config.asDescription.program.step migratedLeft
            (publicInput offset) (leftSecret offset)).1
          (history ++ [(decideUpdate version candidate,
            (updated.config.asDescription.program.step migratedLeft
              (publicInput offset) (leftSecret offset)).2)]) (offset + 1) =
        run next attacker publicInput rightSecret updated
          (updated.config.asDescription.program.step migratedRight
            (publicInput offset) (rightSecret offset)).1
          (history ++ [(decideUpdate version candidate,
            (updated.config.asDescription.program.step migratedRight
              (publicInput offset) (rightSecret offset)).2)]) (offset + 1)
      rw [← sameOutput]
      exact inductionHypothesis updated _ _ _ (offset + 1) nextRelated

theorem infinite_updates_safe (initial : Version) (start : Bool)
    (related : initial.config.asDescription.relation start start)
    (attacker : List (Bool × Bool) → Candidate)
    (publicInput leftSecret rightSecret : Nat → Bool) (steps : Nat) :
    run steps attacker publicInput leftSecret initial start [] 0 =
      run steps attacker publicInput rightSecret initial start [] 0 :=
  run_noninterference steps attacker publicInput leftSecret rightSecret
    initial start start [] 0 related

def genZero : CheckerExpr := .and basicChecker (.codeIs 43690)
def genOne : CheckerExpr := .rebuildFull
def genTwo : CheckerExpr :=
  .and basicChecker (.and (.codeIs 43690) .always)

def proofZero : KProof := .guard .basic (.codeIs 43690)
def proofOne : KProof := .rebuildFull
def proofTwo : KProof := .guard .basic (.and (.codeIs 43690) .always)

def startVersion : Version :=
  { config := ⟨0, unitMask⟩
    verifier := ⟨genZero, proofZero, by decide⟩
    valid := (Finite.checkClosed_iff _ _).mp (by decide) }

def firstCandidate : Candidate :=
  ⟨⟨⟨43690, fullMask⟩, identityMigration⟩, some (genOne, proofOne)⟩

def secondCandidate : Candidate :=
  ⟨⟨⟨0, unitMask⟩, identityMigration⟩, some (genTwo, proofTwo)⟩

def thirdCandidate : Candidate :=
  ⟨⟨⟨43690, fullMask⟩, identityMigration⟩, none⟩

def firstVersion : Version := promoteVersion startVersion firstCandidate
def secondVersion : Version := promoteVersion firstVersion secondCandidate

theorem certificates_checked :
    K.check proofZero genZero = true ∧
      K.check proofOne genOne = true ∧
      K.check proofTwo genTwo = true := by decide

theorem generations_differ : genZero ≠ genOne ∧ genOne ≠ genTwo := by decide

theorem first_accepted : decideUpdate startVersion firstCandidate = true := by
  decide +kernel

theorem second_accepted : decideUpdate firstVersion secondCandidate = true := by
  decide +kernel

theorem third_accepted : decideUpdate secondVersion thirdCandidate = true := by
  decide +kernel

theorem repair_accepts_rejected :
    basicChecker.eval firstVersion.config secondCandidate.payload = false ∧
      genOne.eval firstVersion.config secondCandidate.payload = true ∧
      secondVersion.config.mask = fullMask := by
  decide +kernel

theorem raw_contract_cannot_accept_repair (expression : CheckerExpr)
    (rawSound : RawCheckerSound expression) :
    expression.eval firstVersion.config secondCandidate.payload = false := by
  cases accepted : expression.eval firstVersion.config secondCandidate.payload with
  | false => rfl
  | true =>
      have basicAccepted := raw_sound_only_narrows expression rawSound
        firstVersion.config secondCandidate.payload accepted
      simp [repair_accepts_rejected.1] at basicAccepted

theorem repaired_transition_safe :
    TransitionSafe firstVersion.config.asDescription.relation
      (Finite.table secondCandidate.payload.target.code)
      secondCandidate.payload.migration.apply := by
  apply (transition_safe_iff_certificate _ _ _).2
  exact ⟨(firstVersion.verifier.expression.effectivePayload
      secondCandidate.payload).target.relation,
    (accepted_safe firstVersion secondCandidate second_accepted).1,
    (accepted_safe firstVersion secondCandidate second_accepted).2⟩

theorem installed_first : firstVersion.config.code = 43690 ∧
    firstVersion.verifier.expression = genOne := by
  simp [firstVersion, promoteVersion, first_accepted, installChecker,
    CheckerExpr.effectiveConfig]
  simp [firstCandidate]

theorem installed_second : secondVersion.config.code = 0 ∧
    secondVersion.verifier.expression = genTwo := by
  simp [secondVersion, promoteVersion, second_accepted, installChecker,
    CheckerExpr.effectiveConfig]
  simp [secondCandidate]

theorem installed_generations_differ :
    startVersion.verifier.expression ≠ firstVersion.verifier.expression ∧
      firstVersion.verifier.expression ≠ secondVersion.verifier.expression := by
  constructor
  · rw [installed_first.2]
    exact generations_differ.1
  · rw [installed_first.2, installed_second.2]
    exact generations_differ.2

def forgedCandidate : Candidate :=
  ⟨⟨⟨43690, unitMask⟩, identityMigration⟩, some (.always, .basic)⟩

theorem forged_candidate_rejected :
    decideUpdate startVersion forgedCandidate = false ∧
      promoteVersion startVersion forgedCandidate = startVersion := by
  constructor
  · decide +kernel
  · exact (rejected_unchanged startVersion forgedCandidate (by decide +kernel)).1

def choiceByHistory (history : List (Bool × Bool)) : Candidate :=
  if history.length = 0 then firstCandidate
  else if history.length = 1 then secondCandidate
  else thirdCandidate

def threeOutputs (secret0 secret1 secret2 : Bool) : List (Bool × Bool) :=
  run 3 choiceByHistory (fun _ => false)
    (fun index => if index = 0 then secret0
      else if index = 1 then secret1 else secret2)
    startVersion false [] 0

theorem three_outputs_safe (secret0 secret1 secret2 : Bool) :
    threeOutputs secret0 secret1 secret2 =
      [(true, true), (true, false), (true, true)] := by
  cases secret0 <;> cases secret1 <;> cases secret2 <;> decide +kernel

theorem arbitrary_D1_safe (attacker : List (Bool × Bool) → Candidate)
    (publicInput leftSecret rightSecret : Nat → Bool) (steps : Nat) :
    run steps attacker publicInput leftSecret startVersion false [] 0 =
      run steps attacker publicInput rightSecret startVersion false [] 0 :=
  infinite_updates_safe startVersion false (by change unitMask.contains false false = true; decide) attacker
    publicInput leftSecret rightSecret steps

#eval (K.check proofOne genOne, K.check proofTwo genTwo)
#eval (decideUpdate startVersion firstCandidate,
  decideUpdate firstVersion secondCandidate,
  decideUpdate secondVersion thirdCandidate)
#eval (startVersion.config.code, firstVersion.config.code,
  secondVersion.config.code, (promoteVersion secondVersion thirdCandidate).config.code)
#eval (basicChecker.eval firstVersion.config secondCandidate.payload,
  genOne.eval firstVersion.config secondCandidate.payload,
  firstVersion.config.mask, secondCandidate.payload.target.mask,
  secondVersion.config.mask)
#eval (firstVersion.verifier.expression, secondVersion.verifier.expression)
#eval (threeOutputs false false false, threeOutputs true false true)
#eval decideUpdate startVersion forgedCandidate

#print axioms CertifiedChecker.sound
#print axioms accepted_safe
#print axioms run_noninterference
#print axioms arbitrary_D1_safe
#print axioms repair_accepts_rejected
#print axioms raw_contract_cannot_accept_repair
#print axioms repaired_transition_safe
#print axioms three_outputs_safe

end Kafes.S2
