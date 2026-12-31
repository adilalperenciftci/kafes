import Cekirdek.KucukK

/-! Löb's theorem for a small system whose formulas and proofs are natural numbers.
`box t` says that some number `x` satisfies `chk x t`. -/

namespace Kafes.Sayi

open Kafes.S2

def pair (a b : Nat) : Nat :=
  if a = 0 ∧ b = 0 then 0
  else a % 2 + 2 * (b % 2) + 4 * pair (a / 2) (b / 2)
termination_by a + b
decreasing_by omega

def left (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + 2 * left (n / 4)
termination_by n
decreasing_by omega

def right (n : Nat) : Nat :=
  if n = 0 then 0 else n / 2 % 2 + 2 * right (n / 4)
termination_by n
decreasing_by omega

theorem left_zero : left 0 = 0 := by rw [left]; simp
theorem right_zero : right 0 = 0 := by rw [right]; simp

theorem left_step (n : Nat) : left n = n % 2 + 2 * left (n / 4) := by
  by_cases zero : n = 0
  · subst zero; simp [left_zero]
  · rw [left]; simp [zero]

theorem right_step (n : Nat) : right n = n / 2 % 2 + 2 * right (n / 4) := by
  by_cases zero : n = 0
  · subst zero; simp [right_zero]
  · rw [right]; simp [zero]

theorem unpair (a b : Nat) : left (pair a b) = a ∧ right (pair a b) = b := by
  induction total : a + b using Nat.strongRecOn generalizing a b with
  | ind total hypothesis =>
      by_cases zero : a = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := zero
        rw [pair]; simp [left_zero, right_zero]
      · have smaller := hypothesis (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
        have shape : pair a b = a % 2 + 2 * (b % 2) + 4 * pair (a / 2) (b / 2) := by
          rw [pair]; simp [zero]
        have quarter : pair a b / 4 = pair (a / 2) (b / 2) := by omega
        rw [left_step, right_step, quarter, smaller.1, smaller.2]
        omega

theorem left_le (n : Nat) : left n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n hypothesis =>
      by_cases zero : n = 0
      · subst zero; simp [left_zero]
      · have smaller := hypothesis (n / 4) (by omega)
        rw [left_step]; omega

theorem right_le (n : Nat) : right n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n hypothesis =>
      by_cases zero : n = 0
      · subst zero; simp [right_zero]
      · have smaller := hypothesis (n / 4) (by omega)
        rw [right_step]; omega

inductive Tree where
  | leaf (value : Nat)
  | node (first second : Tree)

def Tree.code : Tree → Nat
  | .leaf value => 2 * value
  | .node first second => 2 * pair first.code second.code + 1

def treeOf (n : Nat) : Tree :=
  if n % 2 = 0 then .leaf (n / 2)
  else .node (treeOf (left (n / 2))) (treeOf (right (n / 2)))
termination_by n
decreasing_by
  · have := left_le (n / 2); omega
  · have := right_le (n / 2); omega

theorem treeOf_code (tree : Tree) : treeOf tree.code = tree := by
  induction tree with
  | leaf value =>
      rw [Tree.code, treeOf]
      have even : 2 * value % 2 = 0 := by omega
      have half : 2 * value / 2 = value := by omega
      simp [even, half]
  | node first second firstBack secondBack =>
      rw [Tree.code, treeOf]
      have odd : ¬ (2 * pair first.code second.code + 1) % 2 = 0 := by omega
      have half : (2 * pair first.code second.code + 1) / 2 =
          pair first.code second.code := by omega
      rw [ite_eq_right odd, half, (unpair _ _).1, (unpair _ _).2, firstBack, secondBack]

class Coded (α : Type) where
  toTree : α → Tree
  ofTree : Tree → Option α
  back : ∀ value, ofTree (toTree value) = some value

def code {α : Type} [Coded α] (value : α) : Nat := (Coded.toTree value).code

def decode (α : Type) [Coded α] (n : Nat) : Option α := Coded.ofTree (treeOf n)

theorem decode_code {α : Type} [Coded α] (value : α) :
    decode α (code value) = some value := by
  unfold decode code
  rw [treeOf_code, Coded.back]

theorem code_injective {α : Type} [Coded α] {first second : α}
    (same : code first = code second) : first = second := by
  have := congrArg (decode α) same
  rw [decode_code, decode_code] at this
  exact Option.some.inj this

inductive Term where
  | var (index : Nat)
  | num (value : Nat)
  | diag (inner : Term)
  | apply (implication premise : Term)
  | witness (proof formula : Term)
  deriving DecidableEq

inductive Formula where
  | sound (checker : CheckerExpr)
  | falsum
  | imp (premise conclusion : Formula)
  | prf (proof formula : Term)
  | box (formula : Term)
  deriving DecidableEq

inductive Proof where
  | weaken (first second : Formula)
  | distribute (first second third : Formula)
  | doubleNegation (formula : Formula)
  | modusPonens (implication premise : Proof)
  | checker (proof : KProof) (expression : CheckerExpr)
  | run (inner : Proof) (formula : Formula)
  | intro (proof formula : Term)
  | elim (index : Nat) (term : Term) (conclusion : Formula) (inner : Proof)
  | applyRule (first second : Term) (premise conclusion : Formula)
  | witnessRule (proof : Term) (formula : Formula)
  | diagOut (proof : Term) (value : Nat)
  | diagIn (proof : Term) (value : Nat)

def tagged (tag : Nat) (body : Tree) : Tree := .node (.leaf tag) body

def checkerTree : CheckerExpr → Tree
  | .closedTarget => .leaf 0
  | .bridge => .leaf 1
  | .rebuildFull => .leaf 2
  | .always => .leaf 3
  | .never => .leaf 4
  | .codeIs value => .node (.leaf 0) (.leaf value)
  | .and first second => .node (.leaf 1) (.node (checkerTree first) (checkerTree second))

def checkerOf : Tree → Option CheckerExpr
  | .leaf 0 => some .closedTarget
  | .leaf 1 => some .bridge
  | .leaf 2 => some .rebuildFull
  | .leaf 3 => some .always
  | .leaf 4 => some .never
  | .node (.leaf 0) (.leaf value) => some (.codeIs value)
  | .node (.leaf 1) (.node first second) =>
      match checkerOf first, checkerOf second with
      | some one, some two => some (.and one two)
      | _, _ => none
  | _ => none

instance : Coded CheckerExpr where
  toTree := checkerTree
  ofTree := checkerOf
  back := by intro value; induction value <;> simp_all [checkerTree, checkerOf]

def kProofTree : KProof → Tree
  | .basic => .leaf 0
  | .rebuildFull => .leaf 1
  | .guard inner condition => .node (kProofTree inner) (checkerTree condition)

def kProofOf : Tree → Option KProof
  | .leaf 0 => some .basic
  | .leaf 1 => some .rebuildFull
  | .node inner condition =>
      match kProofOf inner, checkerOf condition with
      | some one, some two => some (.guard one two)
      | _, _ => none
  | _ => none

theorem checker_back (value : CheckerExpr) : checkerOf (checkerTree value) = some value :=
  Coded.back value

instance : Coded KProof where
  toTree := kProofTree
  ofTree := kProofOf
  back := by intro value; induction value <;> simp_all [kProofTree, kProofOf, checker_back]

theorem kProof_back (value : KProof) : kProofOf (kProofTree value) = some value :=
  Coded.back value

def termTree : Term → Tree
  | .var index => .node (.leaf 0) (.leaf index)
  | .num value => .leaf value
  | .diag inner => .node (.leaf 1) (termTree inner)
  | .apply first second => .node (.leaf 2) (.node (termTree first) (termTree second))
  | .witness first second => .node (.leaf 3) (.node (termTree first) (termTree second))

def termOf : Tree → Option Term
  | .leaf value => some (.num value)
  | .node (.leaf 0) (.leaf index) => some (.var index)
  | .node (.leaf 1) inner => (termOf inner).map .diag
  | .node (.leaf 2) (.node first second) =>
      match termOf first, termOf second with
      | some one, some two => some (.apply one two)
      | _, _ => none
  | .node (.leaf 3) (.node first second) =>
      match termOf first, termOf second with
      | some one, some two => some (.witness one two)
      | _, _ => none
  | _ => none

instance : Coded Term where
  toTree := termTree
  ofTree := termOf
  back := by intro value; induction value <;> simp_all [termTree, termOf]

theorem term_back (value : Term) : termOf (termTree value) = some value :=
  Coded.back value

def formulaTree : Formula → Tree
  | .falsum => .leaf 0
  | .sound checker => .node (.leaf 0) (checkerTree checker)
  | .imp first second => .node (.leaf 1) (.node (formulaTree first) (formulaTree second))
  | .prf first second => .node (.leaf 2) (.node (termTree first) (termTree second))
  | .box term => .node (.leaf 3) (termTree term)

def formulaOf : Tree → Option Formula
  | .leaf 0 => some .falsum
  | .node (.leaf 0) checker => (checkerOf checker).map .sound
  | .node (.leaf 1) (.node first second) =>
      match formulaOf first, formulaOf second with
      | some one, some two => some (.imp one two)
      | _, _ => none
  | .node (.leaf 2) (.node first second) =>
      match termOf first, termOf second with
      | some one, some two => some (.prf one two)
      | _, _ => none
  | .node (.leaf 3) term => (termOf term).map .box
  | _ => none

instance : Coded Formula where
  toTree := formulaTree
  ofTree := formulaOf
  back := by
    intro value
    induction value <;> simp_all [formulaTree, formulaOf, checker_back, term_back]

theorem formula_back (value : Formula) : formulaOf (formulaTree value) = some value :=
  Coded.back value

def proofTree : Proof → Tree
  | .weaken a b => .node (.leaf 0) (.node (formulaTree a) (formulaTree b))
  | .distribute a b c =>
      .node (.leaf 1) (.node (formulaTree a) (.node (formulaTree b) (formulaTree c)))
  | .doubleNegation a => .node (.leaf 2) (formulaTree a)
  | .modusPonens a b => .node (.leaf 3) (.node (proofTree a) (proofTree b))
  | .checker a b => .node (.leaf 4) (.node (kProofTree a) (checkerTree b))
  | .run a b => .node (.leaf 5) (.node (proofTree a) (formulaTree b))
  | .intro a b => .node (.leaf 6) (.node (termTree a) (termTree b))
  | .elim i a b c => .node (.leaf 7)
      (.node (.leaf i) (.node (termTree a) (.node (formulaTree b) (proofTree c))))
  | .applyRule a b c d => .node (.leaf 8)
      (.node (termTree a) (.node (termTree b) (.node (formulaTree c) (formulaTree d))))
  | .witnessRule a b => .node (.leaf 9) (.node (termTree a) (formulaTree b))
  | .diagOut a n => .node (.leaf 10) (.node (termTree a) (.leaf n))
  | .diagIn a n => .node (.leaf 11) (.node (termTree a) (.leaf n))

def proofOf : Tree → Option Proof
  | .node (.leaf 0) (.node a b) =>
      match formulaOf a, formulaOf b with
      | some a, some b => some (.weaken a b)
      | _, _ => none
  | .node (.leaf 1) (.node a (.node b c)) =>
      match formulaOf a, formulaOf b, formulaOf c with
      | some a, some b, some c => some (.distribute a b c)
      | _, _, _ => none
  | .node (.leaf 2) a => (formulaOf a).map .doubleNegation
  | .node (.leaf 3) (.node a b) =>
      match proofOf a, proofOf b with
      | some a, some b => some (.modusPonens a b)
      | _, _ => none
  | .node (.leaf 4) (.node a b) =>
      match kProofOf a, checkerOf b with
      | some a, some b => some (.checker a b)
      | _, _ => none
  | .node (.leaf 5) (.node a b) =>
      match proofOf a, formulaOf b with
      | some a, some b => some (.run a b)
      | _, _ => none
  | .node (.leaf 6) (.node a b) =>
      match termOf a, termOf b with
      | some a, some b => some (.intro a b)
      | _, _ => none
  | .node (.leaf 7) (.node (.leaf i) (.node a (.node b c))) =>
      match termOf a, formulaOf b, proofOf c with
      | some a, some b, some c => some (.elim i a b c)
      | _, _, _ => none
  | .node (.leaf 8) (.node a (.node b (.node c d))) =>
      match termOf a, termOf b, formulaOf c, formulaOf d with
      | some a, some b, some c, some d => some (.applyRule a b c d)
      | _, _, _, _ => none
  | .node (.leaf 9) (.node a b) =>
      match termOf a, formulaOf b with
      | some a, some b => some (.witnessRule a b)
      | _, _ => none
  | .node (.leaf 10) (.node a (.leaf n)) => (termOf a).map (.diagOut · n)
  | .node (.leaf 11) (.node a (.leaf n)) => (termOf a).map (.diagIn · n)
  | _ => none

instance : Coded Proof where
  toTree := proofTree
  ofTree := proofOf
  back := by
    intro value
    induction value <;>
      simp_all [proofTree, proofOf, checker_back, kProof_back, term_back, formula_back]

def Term.subst (replacement : Term) : Term → Term
  | .var index => if index = 0 then replacement else .var index
  | .num value => .num value
  | .diag inner => .diag (Term.subst replacement inner)
  | .apply first second =>
      .apply (Term.subst replacement first) (Term.subst replacement second)
  | .witness first second =>
      .witness (Term.subst replacement first) (Term.subst replacement second)

def Formula.subst (replacement : Term) : Formula → Formula
  | .sound checker => .sound checker
  | .falsum => .falsum
  | .imp first second => .imp (first.subst replacement) (second.subst replacement)
  | .prf first second =>
      .prf (Term.subst replacement first) (Term.subst replacement second)
  | .box term => .box (Term.subst replacement term)

def Formula.Closed (formula : Formula) : Prop :=
  ∀ replacement, formula.subst replacement = formula

def Term.occurs (index : Nat) : Term → Bool
  | .var other => other == index
  | .num _ => false
  | .diag inner => inner.occurs index
  | .apply first second => first.occurs index || second.occurs index
  | .witness first second => first.occurs index || second.occurs index

def Formula.occurs (index : Nat) : Formula → Bool
  | .sound _ => false
  | .falsum => false
  | .imp first second => first.occurs index || second.occurs index
  | .prf first second => first.occurs index || second.occurs index
  | .box term => term.occurs index

/-- Formülün sayısını, kendi sayısı içine konmuş formülün sayısına götürür. -/
def runDiag (n : Nat) : Nat :=
  match decode Formula n with
  | some formula => code (formula.subst (.num n))
  | none => 0

/-- İki ispat sayısından modus ponens ispatının sayısı. -/
def runApply (first second : Nat) : Nat :=
  match decode Proof first, decode Proof second with
  | some one, some two => code (Proof.modusPonens one two)
  | _, _ => 0

def witnessProof (proof : Proof) (formula : Formula) : Proof :=
  .modusPonens (.intro (.num (code proof)) (.num (code formula))) (.run proof formula)

/-- `p`, `n`yi ispatlıyorsa "`n`nin ispatı var" önermesinin ispat sayısı. -/
def runWitness (proof formula : Nat) : Nat :=
  match decode Proof proof, decode Formula formula with
  | some one, some two => code (witnessProof one two)
  | _, _ => 0

def Term.value (environment : Nat → Nat) : Term → Nat
  | .var index => environment index
  | .num value => value
  | .diag inner => runDiag (inner.value environment)
  | .apply first second => runApply (first.value environment) (second.value environment)
  | .witness first second =>
      runWitness (first.value environment) (second.value environment)

/-- `⌜formula⌝`: formülün sayısı. -/
def quote (formula : Formula) : Term := .num (code formula)

def boxed (formula : Formula) : Formula := .box (quote formula)

def reflection (formula : Formula) : Formula := .imp (boxed formula) formula

def applyImplication : Option Formula → Option Formula → Option Formula
  | some (.imp premise conclusion), some given =>
      if premise = given then some conclusion else none
  | _, _ => none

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
  | .run inner formula =>
      if inner.conclusion = some formula then
        some (.prf (.num (code inner)) (quote formula)) else none
  | .intro proof formula => some (.imp (.prf proof formula) (.box formula))
  | .elim index term conclusion inner =>
      if inner.conclusion = some (.imp (.prf (.var index) term) conclusion) ∧
          term.occurs index = false ∧ conclusion.occurs index = false then
        some (.imp (.box term) conclusion) else none
  | .applyRule first second premise conclusion =>
      some (.imp (.prf first (quote (.imp premise conclusion)))
        (.imp (.prf second (quote premise))
          (.prf (.apply first second) (quote conclusion))))
  | .witnessRule proof formula =>
      some (.imp (.prf proof (quote formula))
        (.prf (.witness proof (quote formula)) (quote (boxed formula))))
  | .diagOut proof value =>
      some (.imp (.prf proof (.diag (.num value))) (.prf proof (.num (runDiag value))))
  | .diagIn proof value =>
      some (.imp (.prf proof (.num (runDiag value))) (.prf proof (.diag (.num value))))

/-- Sayılar üzerinde çalışan denetçi: `p` sayısı `n` sayılı formülü ispatlıyor mu? -/
def chk (p n : Nat) : Bool :=
  match decode Proof p with
  | some proof =>
      match proof.conclusion with
      | some formula => code formula == n
      | none => false
  | none => false

def Provable (formula : Formula) : Prop := ∃ p : Nat, chk p (code formula) = true

theorem chk_iff (p : Nat) (formula : Formula) :
    chk p (code formula) = true ↔
      ∃ proof, decode Proof p = some proof ∧ proof.conclusion = some formula := by
  unfold chk
  constructor
  · intro accepted
    cases decoded : decode Proof p with
    | none => simp [decoded] at accepted
    | some proof =>
        cases concluded : proof.conclusion with
        | none => simp [decoded, concluded] at accepted
        | some found =>
            simp only [decoded, concluded, beq_iff_eq] at accepted
            exact ⟨proof, rfl, concluded.trans (congrArg some (code_injective accepted))⟩
  · rintro ⟨proof, decoded, concluded⟩
    simp [decoded, concluded]

theorem chk_code {proof : Proof} {formula : Formula}
    (concluded : proof.conclusion = some formula) :
    chk (code proof) (code formula) = true :=
  (chk_iff _ _).mpr ⟨proof, decode_code proof, concluded⟩

theorem provable_iff (formula : Formula) :
    Provable formula ↔ ∃ proof : Proof, proof.conclusion = some formula := by
  constructor
  · rintro ⟨p, accepted⟩
    obtain ⟨proof, _, concluded⟩ := (chk_iff p formula).mp accepted
    exact ⟨proof, concluded⟩
  · rintro ⟨proof, concluded⟩
    exact ⟨code proof, chk_code concluded⟩

theorem witness_conclusion {proof : Proof} {formula : Formula}
    (concluded : proof.conclusion = some formula) :
    (witnessProof proof formula).conclusion = some (boxed formula) := by
  simp [witnessProof, Proof.conclusion, concluded, applyImplication, quote, boxed]

def Truth (interpretation : CheckerExpr → Prop) (environment : Nat → Nat) :
    Formula → Prop
  | .sound checker => interpretation checker
  | .falsum => False
  | .imp premise conclusion =>
      Truth interpretation environment premise →
        Truth interpretation environment conclusion
  | .prf proof formula =>
      chk (proof.value environment) (formula.value environment) = true
  | .box formula => ∃ p : Nat, chk p (formula.value environment) = true

def update (environment : Nat → Nat) (index value : Nat) : Nat → Nat :=
  fun other => if other = index then value else environment other

theorem value_update (environment : Nat → Nat) (index value : Nat) (term : Term)
    (absent : term.occurs index = false) :
    term.value (update environment index value) = term.value environment := by
  induction term with
  | var other =>
      have different : other ≠ index := by simpa [Term.occurs] using absent
      simp [Term.value, update, different]
  | num _ => rfl
  | diag inner hypothesis =>
      simp only [Term.value]; rw [hypothesis absent]
  | apply first second one two =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at absent
      simp only [Term.value]; rw [one absent.1, two absent.2]
  | witness first second one two =>
      simp only [Term.occurs, Bool.or_eq_false_iff] at absent
      simp only [Term.value]; rw [one absent.1, two absent.2]

theorem truth_update (interpretation : CheckerExpr → Prop) (environment : Nat → Nat)
    (index value : Nat) (formula : Formula) (absent : formula.occurs index = false) :
    Truth interpretation (update environment index value) formula ↔
      Truth interpretation environment formula := by
  induction formula with
  | sound _ => exact Iff.rfl
  | falsum => exact Iff.rfl
  | imp first second one two =>
      simp only [Formula.occurs, Bool.or_eq_false_iff] at absent
      simp only [Truth]; rw [one absent.1, two absent.2]
  | prf first second =>
      simp only [Formula.occurs, Bool.or_eq_false_iff] at absent
      simp only [Truth]
      rw [value_update _ _ _ _ absent.1, value_update _ _ _ _ absent.2]
  | box term =>
      simp only [Truth]; rw [value_update _ _ _ _ absent]

theorem truth_boxed_iff (interpretation : CheckerExpr → Prop)
    (environment : Nat → Nat) (formula : Formula) :
    Truth interpretation environment (boxed formula) ↔ Provable formula := Iff.rfl

theorem truth_of_proof (interpretation : CheckerExpr → Prop)
    (respectsK : ∀ proof expression, K.check proof expression = true →
      interpretation expression) (proof : Proof) :
    ∀ formula, proof.conclusion = some formula →
      ∀ environment, Truth interpretation environment formula := by
  induction proof with
  | weaken first second =>
      intro formula checked environment
      cases Option.some.inj checked
      exact fun firstTrue _ => firstTrue
  | distribute first second third =>
      intro formula checked environment
      cases Option.some.inj checked
      exact fun both one given => both given (one given)
  | doubleNegation inner =>
      intro formula checked environment
      cases Option.some.inj checked
      exact fun notNot => Classical.byContradiction notNot
  | modusPonens implication premise implicationTrue premiseTrue =>
      intro formula checked environment
      simp only [Proof.conclusion] at checked
      unfold applyImplication at checked
      split at checked
      · rename_i left right given leftEq rightEq
        split at checked
        · rename_i same
          cases Option.some.inj checked
          exact implicationTrue _ leftEq environment
            (same ▸ premiseTrue _ rightEq environment)
        · cases checked
      · cases checked
  | checker inner expression =>
      intro formula checked environment
      simp only [Proof.conclusion] at checked
      split at checked
      · rename_i accepted
        cases Option.some.inj checked
        exact respectsK inner expression accepted
      · cases checked
  | run inner target _ =>
      intro formula checked environment
      simp only [Proof.conclusion] at checked
      split at checked
      · rename_i concluded
        cases Option.some.inj checked
        exact chk_code concluded
      · cases checked
  | intro proof target =>
      intro formula checked environment
      cases Option.some.inj checked
      exact fun accepted => ⟨_, accepted⟩
  | elim index term conclusion inner innerTrue =>
      intro formula checked environment
      simp only [Proof.conclusion] at checked
      split at checked
      · rename_i conditions
        obtain ⟨concluded, termFree, conclusionFree⟩ := conditions
        cases Option.some.inj checked
        rintro ⟨p, accepted⟩
        apply (truth_update interpretation environment index p conclusion
          conclusionFree).mp
        apply innerTrue _ concluded (update environment index p)
        show chk ((Term.var index).value _) (term.value _) = true
        rw [value_update _ _ _ _ termFree]
        simpa [Term.value, update] using accepted
      · cases checked
  | applyRule first second premise conclusion =>
      intro formula checked environment
      cases Option.some.inj checked
      intro implicationAccepted premiseAccepted
      obtain ⟨one, oneDecoded, oneConcluded⟩ := (chk_iff _ _).mp implicationAccepted
      obtain ⟨two, twoDecoded, twoConcluded⟩ := (chk_iff _ _).mp premiseAccepted
      show chk (runApply _ _) (code conclusion) = true
      simp only [runApply, oneDecoded, twoDecoded]
      apply chk_code
      simp [Proof.conclusion, oneConcluded, twoConcluded, applyImplication]
  | witnessRule proof target =>
      intro formula checked environment
      cases Option.some.inj checked
      intro accepted
      obtain ⟨found, decoded, concluded⟩ := (chk_iff _ _).mp accepted
      show chk (runWitness _ (code target)) (code (boxed target)) = true
      simp only [runWitness, decoded, decode_code]
      exact chk_code (witness_conclusion concluded)
  | diagOut proof value =>
      intro formula checked environment
      cases Option.some.inj checked
      exact fun accepted => accepted
  | diagIn proof value =>
      intro formula checked environment
      cases Option.some.inj checked
      exact fun accepted => accepted

theorem provable_true {formula : Formula} (given : Provable formula)
    (environment : Nat → Nat) : Truth CheckerSound environment formula := by
  obtain ⟨proof, concluded⟩ := (provable_iff formula).mp given
  exact truth_of_proof CheckerSound K.sound proof formula concluded environment

/-- Hiçbir sayı çelişkinin ispatı değildir. -/
theorem consistent (p : Nat) : chk p (code Formula.falsum) = false := by
  cases accepted : chk p (code Formula.falsum) with
  | false => rfl
  | true => exact (provable_true ⟨p, accepted⟩ (fun _ => 0)).elim

theorem conservative (expression : CheckerExpr) :
    Provable (.sound expression) ↔ ∃ proof, K.check proof expression = true := by
  constructor
  · intro given
    obtain ⟨proof, concluded⟩ := (provable_iff _).mp given
    exact truth_of_proof (fun candidate => ∃ inner, K.check inner candidate = true)
      (fun inner _ accepted => ⟨inner, accepted⟩) proof _ concluded (fun _ => 0)
  · rintro ⟨proof, checked⟩
    exact (provable_iff _).mpr ⟨.checker proof expression, by simp [Proof.conclusion, checked]⟩

theorem byRule (proof : Proof) {formula : Formula}
    (concluded : proof.conclusion = some formula) : Provable formula :=
  (provable_iff _).mpr ⟨proof, concluded⟩

theorem mp {premise conclusion : Formula}
    (implication : Provable (.imp premise conclusion)) (given : Provable premise) :
    Provable conclusion := by
  obtain ⟨one, oneConcluded⟩ := (provable_iff _).mp implication
  obtain ⟨two, twoConcluded⟩ := (provable_iff _).mp given
  exact byRule (.modusPonens one two)
    (by simp [Proof.conclusion, oneConcluded, twoConcluded, applyImplication])

theorem compose {first middle last : Formula}
    (one : Provable (.imp first middle)) (two : Provable (.imp middle last)) :
    Provable (.imp first last) :=
  mp (mp (byRule (.distribute first middle last) rfl)
    (mp (byRule (.weaken _ first) rfl) two)) one

theorem underPremise {premise middle conclusion : Formula}
    (one : Provable (.imp premise middle))
    (two : Provable (.imp premise (.imp middle conclusion))) :
    Provable (.imp premise conclusion) :=
  mp (mp (byRule (.distribute premise middle conclusion) rfl) two) one

theorem precompose {first middle : Formula} (last : Formula)
    (one : Provable (.imp first middle)) :
    Provable (.imp (.imp middle last) (.imp first last)) :=
  underPremise (mp (byRule (.weaken _ (.imp middle last)) rfl) one)
    (compose (byRule (.weaken (.imp middle last) first) rfl)
      (byRule (.distribute first middle last) rfl))

theorem swap {first second conclusion : Formula}
    (given : Provable (.imp first (.imp second conclusion))) :
    Provable (.imp second (.imp first conclusion)) :=
  compose (byRule (.weaken second first) rfl)
    (mp (byRule (.distribute first second conclusion) rfl) given)

theorem eliminate (index : Nat) {term : Term} {conclusion : Formula}
    (given : Provable (.imp (.prf (.var index) term) conclusion))
    (termFree : term.occurs index = false)
    (conclusionFree : conclusion.occurs index = false) :
    Provable (.imp (.box term) conclusion) := by
  obtain ⟨inner, concluded⟩ := (provable_iff _).mp given
  exact byRule (.elim index term conclusion inner)
    (by simp [Proof.conclusion, concluded, termFree, conclusionFree])

/-- HBL1: ispat sayısını çalıştırıp varlık girişi uygula. -/
theorem necessitation {formula : Formula} (given : Provable formula) :
    Provable (boxed formula) := by
  obtain ⟨proof, concluded⟩ := (provable_iff _).mp given
  exact byRule (witnessProof proof formula) (witness_conclusion concluded)

/-- HBL2: modus ponens işlemi ve varlık kurallarından. -/
theorem box_distribute (premise conclusion : Formula) :
    Provable (.imp (boxed (.imp premise conclusion))
      (.imp (boxed premise) (boxed conclusion))) := by
  have step : Provable (.imp (.prf (.var 0) (quote (.imp premise conclusion)))
      (.imp (.prf (.var 1) (quote premise)) (boxed conclusion))) := by
    have rule := byRule (.applyRule (.var 0) (.var 1) premise conclusion) rfl
    have enter := byRule (.intro (.apply (.var 0) (.var 1)) (quote conclusion)) rfl
    exact compose rule (mp (byRule (.distribute _ _ _) rfl)
      (mp (byRule (.weaken _ _) rfl) enter))
  have inner := eliminate 1 (swap step) rfl rfl
  exact eliminate 0 (swap inner) rfl rfl

/-- HBL3: tanık işlemi ve varlık kurallarından. -/
theorem box_internal (formula : Formula) :
    Provable (.imp (boxed formula) (boxed (boxed formula))) :=
  eliminate 0
    (compose (byRule (.witnessRule (.var 0) formula) rfl)
      (byRule (.intro (.witness (.var 0) (quote formula)) (quote (boxed formula))) rfl))
    rfl rfl

theorem box_diagOut (value : Nat) :
    Provable (.imp (.box (.diag (.num value))) (.box (.num (runDiag value)))) :=
  eliminate 0 (compose (byRule (.diagOut (.var 0) value) rfl)
    (byRule (.intro (.var 0) (.num (runDiag value))) rfl)) rfl rfl

theorem box_diagIn (value : Nat) :
    Provable (.imp (.box (.num (runDiag value))) (.box (.diag (.num value)))) :=
  eliminate 0 (compose (byRule (.diagIn (.var 0) value) rfl)
    (byRule (.intro (.var 0) (.diag (.num value))) rfl)) rfl rfl

def template (formula : Formula) : Formula := .imp (.box (.diag (.var 0))) formula

def fixedPoint (formula : Formula) : Formula :=
  (template formula).subst (quote (template formula))

theorem runDiag_template (formula : Formula) :
    runDiag (code (template formula)) = code (fixedPoint formula) := by
  unfold runDiag
  rw [decode_code]
  rfl

theorem fixedPoint_shape {formula : Formula} (closed : formula.Closed) :
    fixedPoint formula =
      .imp (.box (.diag (.num (code (template formula))))) formula := by
  show Formula.imp _ (formula.subst _) = _
  rw [closed]
  rfl

theorem diagonal_forward {formula : Formula} (closed : formula.Closed) :
    Provable (.imp (fixedPoint formula)
      (.imp (boxed (fixedPoint formula)) formula)) := by
  have step := precompose formula (box_diagIn (code (template formula)))
  rw [runDiag_template, ← fixedPoint_shape closed] at step
  exact step

theorem diagonal_backward {formula : Formula} (closed : formula.Closed) :
    Provable (.imp (.imp (boxed (fixedPoint formula)) formula)
      (fixedPoint formula)) := by
  have step := precompose formula (box_diagOut (code (template formula)))
  rw [runDiag_template, ← fixedPoint_shape closed] at step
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
    exact mp (byRule (.weaken formula (boxed formula)) rfl) given

def consistencyStatement : Formula := reflection .falsum

/-- Hiçbir sayı çelişkiyi ispatlamaz; ama bunu söyleyen önermeyi de
hiçbir sayı ispatlamaz, hiçbir sayı çürütmez. -/
theorem consistency_true_but_undecided :
    (∀ p, chk p (code Formula.falsum) = false) ∧
      (∀ p, chk p (code consistencyStatement) = false) ∧
      (∀ p, chk p (code (Formula.imp consistencyStatement .falsum)) = false) := by
  refine ⟨consistent, fun p => ?_, fun p => ?_⟩
  · cases accepted : chk p (code consistencyStatement) with
    | false => rfl
    | true =>
        obtain ⟨q, contradiction⟩ :=
          (reflection_iff (formula := .falsum) (fun _ => rfl)).mp ⟨p, accepted⟩
        simp [consistent q] at contradiction
  · cases accepted : chk p (code (Formula.imp consistencyStatement .falsum)) with
    | false => rfl
    | true =>
        refine (provable_true ⟨p, accepted⟩ (fun _ => 0) ?_).elim
        rintro ⟨q, contradiction⟩
        have never := consistent q
        rw [show code Formula.falsum = (quote .falsum).value (fun _ => 0) from rfl,
          contradiction] at never
        cases never

theorem self_trust_true (expression : CheckerExpr) (environment : Nat → Nat) :
    Truth CheckerSound environment (reflection (.sound expression)) := fun given =>
  provable_true ((truth_boxed_iff _ _ _).mp given) environment

theorem self_trust_iff (expression : CheckerExpr) :
    Provable (reflection (.sound expression)) ↔
      ∃ proof, K.check proof expression = true :=
  (reflection_iff (fun _ => rfl)).trans (conservative expression)

theorem no_uniform_self_trust :
    ¬ ∀ expression, Provable (reflection (.sound expression)) := by
  intro all
  obtain ⟨proof, checked⟩ := (self_trust_iff .bridge).mp (all .bridge)
  exact bridge_only_unsound (K.sound proof .bridge checked)

#eval code Formula.falsum
#eval code (Formula.sound basicChecker)
#eval code (Proof.checker .basic basicChecker)
#guard chk (code (Proof.checker .basic basicChecker)) (code (Formula.sound basicChecker))
#guard !chk (code (Proof.checker .basic .always)) (code (Formula.sound .always))
#guard (List.range 20000).all fun p => !chk p (code Formula.falsum)
-- Değişken sonuçta serbestken varlık çıkışı reddedilir.
#guard !chk (code (Proof.elim 0 (quote .falsum) (.box (.var 0))
    (.intro (.var 0) (quote .falsum))))
  (code (Formula.imp (.box (quote .falsum)) (.box (.var 0))))
-- Tek basamağı bozulan ispat sayısı reddedilir.
#guard (List.range 40).all fun i =>
  !chk (code (Proof.checker .basic basicChecker) ^^^ (1 <<< i))
    (code (Formula.sound basicChecker))

#print axioms unpair
#print axioms decode_code
#print axioms provable_true
#print axioms consistent
#print axioms conservative
#print axioms necessitation
#print axioms box_distribute
#print axioms box_internal
#print axioms diagonal_forward
#print axioms diagonal_backward
#print axioms lob
#print axioms reflection_iff
#print axioms consistency_true_but_undecided
#print axioms self_trust_iff
#print axioms no_uniform_self_trust

end Kafes.Sayi
