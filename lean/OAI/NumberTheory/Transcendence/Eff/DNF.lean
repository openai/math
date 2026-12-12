module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

public import OAI.NumberTheory.Transcendence.Geo.SA.QE
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.Nonuniform

/-!
# Effective formulas in disjunctive normal form

Also: an applicative operation on tasks for gathering a finite list of
parameters. Used to rename variables (even when variable equality cannot
be decided).

Final section deduces noneffective QE from `EffQE`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

namespace DNF

variable {V W Z : Type}

abbrev Literal (V : Type) := MvPolynomial V ℤ × Bool
abbrev Clause (V : Type) := List (Literal V)

def Test (i : Literal V) (x : V → ℝ) : Prop :=
  i.2 = true ↔ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x i.1

def Sat (c : Clause V) (x : V → ℝ) : Prop :=
  ∀ i ∈ c, Test i x

theorem eval_iff (d : DNF V) (x : V → ℝ) :
    d.eval x ↔ ∃ c ∈ d, Sat c x := Iff.rfl

def top : DNF V := [[]]
def bot : DNF V := []
def lit (p : MvPolynomial V ℤ) (b : Bool) : DNF V := [[(p, b)]]

def conj (d e : DNF V) : DNF V :=
  d.flatMap fun c => e.map fun c' => c ++ c'

def disj (d e : DNF V) : DNF V := d ++ e

def allOf (l : List (DNF V)) : DNF V := l.foldr conj top
def anyOf (l : List (DNF V)) : DNF V := l.foldr disj bot

def notClause (c : Clause V) : DNF V := anyOf (c.map fun i => lit i.1 !i.2)
def neg (d : DNF V) : DNF V := allOf (d.map notClause)

@[simp] theorem eval_top (x : V → ℝ) : top.eval x := by simp [top, eval]
@[simp] theorem eval_bot (x : V → ℝ) : ¬ bot.eval x := by simp [bot, eval]

@[simp] theorem eval_lit (p : MvPolynomial V ℤ) (b : Bool) (x : V → ℝ) :
    (lit p b).eval x ↔ (b = true ↔ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) := by
  simp [lit, eval, -Prod.forall]

@[simp] theorem eval_conj (d e : DNF V) (x : V → ℝ) :
    (d.conj e).eval x ↔ d.eval x ∧ e.eval x := by
  simp [conj, eval, or_imp, forall_and, -Prod.forall]
  exact ⟨fun ⟨a, h, b, k, s, t⟩ => ⟨⟨a, h, s⟩,⟨b, k, t⟩⟩, fun ⟨⟨a, h, s⟩,⟨b, k, t⟩⟩ => ⟨a, h, b, k, s, t⟩⟩

@[simp] theorem eval_disj (d e : DNF V) (x : V → ℝ) :
    (d.disj e).eval x ↔ d.eval x ∨ e.eval x := by
  simp [disj, eval, or_and_right, exists_or]

@[simp] theorem eval_allOf (l : List (DNF V)) (x : V → ℝ) :
    (allOf l).eval x ↔ ∀ d ∈ l, d.eval x := by
  induction l with
  | nil => simp [allOf]
  | cons d l ih =>
    change (d.conj (allOf l)).eval x ↔ _
    simp [ih]

@[simp] theorem eval_anyOf (l : List (DNF V)) (x : V → ℝ) :
    (anyOf l).eval x ↔ ∃ d ∈ l, d.eval x := by
  induction l with
  | nil => simp [anyOf]
  | cons d l ih =>
    change (d.disj (anyOf l)).eval x ↔ _
    simp [ih]

theorem eval_notClause (c : Clause V) (x : V → ℝ) :
    (notClause c).eval x ↔ ¬ Sat c x := by
  simp [notClause, Sat, Test, -Prod.forall, -Prod.exists, not_iff]

@[simp] theorem eval_neg (d : DNF V) (x : V → ℝ) :
    d.neg.eval x ↔ ¬ d.eval x := by
  rw [eval_iff d]
  simp [neg, eval_notClause]

def mapLit (f : MvPolynomial V ℤ → MvPolynomial W ℤ) (i : Literal V) : Literal W := (f i.1, i.2)
def mapClause (f : MvPolynomial V ℤ → MvPolynomial W ℤ) (c : Clause V) : Clause W :=
  c.map (mapLit f)
def mapPoly (f : MvPolynomial V ℤ → MvPolynomial W ℤ) (d : DNF V) : DNF W :=
  d.map (mapClause f)

def rename (f : V → W) : DNF V → DNF W := mapPoly (MvPolynomial.rename f)

def bind (f : V → MvPolynomial W ℤ) : DNF V → DNF W := mapPoly (MvPolynomial.bind₁ f)

theorem eval_mapPoly (f : MvPolynomial V ℤ → MvPolynomial W ℤ) (x : W → ℝ) (y : V → ℝ)
    (h : ∀ p, MvPolynomial.eval₂ (Int.castRingHom ℝ) x (f p) =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) y p)
    (d : DNF V) :
    (mapPoly f d).eval x ↔ d.eval y := by
  simp [mapPoly, eval, mapClause, mapLit, -Prod.exists, -Prod.forall, h]

@[simp] theorem eval_rename (f : V → W) (d : DNF V) (x : W → ℝ) :
    (d.rename f).eval x ↔ d.eval (x ∘ f) :=
  eval_mapPoly _ _ _ (MvPolynomial.eval₂_rename _ _ _) _

@[simp] theorem eval_bind (f : V → MvPolynomial W ℤ) (d : DNF V) (x : W → ℝ) :
    (d.bind f).eval x ↔ d.eval (fun i => MvPolynomial.eval₂ (Int.castRingHom ℝ) x (f i)) :=
  eval_mapPoly _ _ _ (MvPolynomial.aeval_bind₁ _ _) _

@[effect] theorem can_top :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.top V)) := by
  unfold DNF.top
  eff

@[effect] theorem can_bot :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.bot V)) := by
  unfold DNF.bot
  eff

@[effect] theorem can_lit :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.lit V)) := by
  unfold DNF.lit
  eff

@[effect] theorem can_conj :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.conj V)) := by
  unfold DNF.conj
  eff

@[effect] theorem can_disj :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.disj V)) := by
  unfold DNF.disj
  eff

@[effect] theorem can_allOf :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.allOf V)) := by
  unfold DNF.allOf
  eff

@[effect] theorem can_anyOf :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.anyOf V)) := by
  unfold DNF.anyOf
  eff

@[effect] theorem can_notClause :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.notClause V)) := by
  unfold DNF.notClause
  eff

@[effect] theorem can_neg :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.neg V)) := by
  unfold DNF.neg
  eff

@[effect] theorem can_mapLit :
    Can (ALL (V : Type) (W : Type) [ERep V] [ERep W],
      getE (@DNF.mapLit V W)) := by
  unfold DNF.mapLit
  eff

@[effect] theorem can_mapClause :
    Can (ALL (V : Type) (W : Type) [ERep V] [ERep W],
      getE (@DNF.mapClause V W)) := by
  unfold DNF.mapClause
  eff

@[effect] theorem can_mapPoly :
    Can (ALL (V : Type) (W : Type) [ERep V] [ERep W],
      getE (@DNF.mapPoly V W)) := by
  unfold DNF.mapPoly
  eff

@[effect] theorem can_rename :
    Can (ALL (V : Type) (W : Type) [ERep V] [ERep W],
      getE (@DNF.rename V W)) := by
  unfold DNF.rename
  eff

@[effect] theorem can_bind :
    Can (ALL (V : Type) (W : Type) [ERep V] [ERep W],
      getE (@DNF.bind V W)) := by
  unfold DNF.bind
  eff

end DNF

/-! ## Gathering finite support -/

universe u

abbrev EnvTask (V : Type u) := ∀ n : ℕ, (Fin n → V) → ETask

/-- Solve task after gathering enough parameters. Synthesize a finite
environment, and prepare to solve the task in any finite environment
that extends this. -/
def gather {V : Type u} [ERep V] (A : EnvTask V) : ETask :=
  SOME n, SOME v : Fin n → V,
    getE n ∧ₑ getE v ∧ₑ
    INPUT (m : ℕ) (w : Fin m → V) (e : Fin n → Fin m), ALL (_ : w ∘ e = v), A m w

namespace Gather

/-- Discharge: you get a finite environment and solution. -/
theorem run :
    Can (ALL (V : Type*) [ERep V] (A : EnvTask V),
      gather A ⟶ₑ SOME n, SOME v : Fin n → V, getE n ∧ₑ getE v ∧ₑ A n v) := by
  eff_intro' V A +h
  eff_obtain n v (data) := h
  eff_use n
  eff_use v
  eff_split
  · eff
  eff_split
  · eff
  eff_apply data eff_snd eff_snd n v id rfl <;> eff

theorem unit :
    Can (ALL (V : Type*) [ERep V] (A : EnvTask V),
      (INPUT n v, A n v) ⟶ₑ gather A) := by
  eff_intro' V A
  eff_use 0
  eff_use Fin.elim0
  eff

theorem ap :
    Can (ALL (V : Type*) [ERep V] (A B : EnvTask V),
      gather A ⟶ₑ gather (fun n v => A n v ⟶ₑ B n v) ⟶ₑ gather B) := by
  eff_intro' V A B +h +k
  eff_obtain m v (alg) := h
  eff_obtain n w (fn) := k
  eff_use m + n
  eff_use Fin.append v w
  eff_split
  · eff
  eff_split
  · unfold Fin.append; eff
  eff_intro l u e he
  eff_apply fn eff_snd eff_snd l u (e ∘ Fin.natAdd m)
  · rw [← Function.comp_assoc, he]; ext; simp
  · eff
  · eff
  · eff
  · eff_apply alg eff_snd eff_snd l u (e ∘ Fin.castAdd n)
    · rw [← Function.comp_assoc, he]; ext; simp
    all_goals eff

theorem variable_pick :
    Can (ALL (V : Type*) [ERep V], INPUT x : V,
      gather (fun n v => FIND i : Fin n, v i = x)) := by
  eff_intro' V x
  eff_use 1
  eff_use fun _ => x
  eff_split
  · eff
  eff_split
  · eff
  eff_intro _ w e he
  eff_use e 0
  · eff
  · exact congrFun he 0

theorem list :
    Can (ALL (V : Type*) [ERep V] (α : Type*) [ERep α]
        (β : ℕ → Type*) [∀ n, ERep (β n)]
        (f : ∀ n, (Fin n → V) → β n → α),
      (INPUT a : α, gather (fun n v => FIND b : β n, f n v b = a)) ⟶ₑ
      INPUT l : List α, gather (fun n v => FIND k : List (β n), k.map (f n v) = l)) := by
  eff_intro' V α β f +h
  eff_list_induction a l ih
  · eff_apply unit
    eff_intro _ _
    eff_use []
    · eff
    · rfl
  · eff_apply ap V (fun n v => FIND k : List (β n), k.map (f n v) = l)
    · eff_apply ih
    eff_apply ap V (fun n v => FIND b : β n, f n v b = a)
    · eff_apply h; eff
    eff_apply unit
    eff_intro n v s t
    eff_obtain b hb := s
    eff_obtain k hk := t
    eff_use b :: k
    · eff
    · rw [List.map_cons, hb, hk]

open MvPolynomial in
/-- Lift any operation for gathering variables (i.e. finding a
variable whose rename gives the input variable) to gather polynomials. -/
theorem mvPolynomial :
    Can (ALL (V : Type*) [ERep V] (σ : Type*) [ERep σ]
        (τ : ℕ → Type*) [∀ n, ERep (τ n)]
        (r : ∀ n, (Fin n → V) → τ n → σ)
        (R : Type*) [CommSemiring R] [ERep R],
      (INPUT x : σ, gather (fun n v => FIND i : τ n, r n v i = x)) ⟶ₑ
      INPUT p : MvPolynomial σ R,
        gather (fun n v => FIND q : MvPolynomial (τ n) R, rename (r n v) q = p)) := by
  eff_intro' V σ τ r R +g
  let A (p : MvPolynomial σ R) : EnvTask V :=
    fun n v => FIND q : MvPolynomial (τ n) R, rename (r n v) q = p
  eff_apply Mv.can_induction R σ (fun p => gather (A p))
  · eff_apply unit
    eff_intro _ _
    eff_use 0
    · eff
    · rw [map_zero]
  · eff_intro a
    eff_apply unit
    eff_intro _ _
    eff_use C a
    · eff
    · rw [rename_C]
  · eff_intro p q ih jh
    eff_apply ap V (A q)
    · eff_apply jh
    eff_apply ap V (A p)
    · eff_apply ih
    eff_apply unit
    eff_intro n v s t
    eff_obtain p' hp := s
    eff_obtain q' hq := t
    eff_use p' + q'
    · eff
    · rw [map_add, hp, hq]
  · eff_intro p x ih
    eff_apply ap V (A p)
    · eff_apply ih
    eff_apply ap V (fun n v => FIND i : τ n, r n v i = x)
    · eff_apply g; eff
    eff_apply unit
    eff_intro n v s t
    eff_obtain i hi := s
    eff_obtain q hq := t
    eff_use q * X i
    · eff
    · rw [map_mul, hq, rename_X, hi]

theorem dnf :
    Can (ALL (V : Type*) [ERep V] (σ : Type) [ERep σ]
        (τ : ℕ → Type) [∀ n, ERep (τ n)]
        (r : ∀ n, (Fin n → V) → τ n → σ),
      (INPUT x : σ, gather (fun n v => FIND i : τ n, r n v i = x)) ⟶ₑ
      INPUT d : DNF σ, gather (fun n v => FIND e : DNF (τ n), e.rename (r n v) = d)) := by
  eff_intro' V σ τ r +h
  eff_apply list V (DNF.Clause σ) (fun n => DNF.Clause (τ n))
    (fun n v => DNF.mapClause (MvPolynomial.rename (r n v)))
  eff_apply list V (DNF.Literal σ) (fun n => DNF.Literal (τ n))
    (fun n v => DNF.mapLit (MvPolynomial.rename (r n v)))
  eff_intro i
  eff_apply ap V (fun n v =>
    FIND q : MvPolynomial (τ n) ℤ, MvPolynomial.rename (r n v) q = i.1)
  · eff_apply mvPolynomial V σ τ r ℤ
    · eff_apply h
    · eff
  eff_apply unit
  eff_intro _ _ s
  eff_obtain q hq := s
  eff_use (q, i.2)
  · eff
  · exact Prod.ext hq rfl

theorem variable_sum :
    Can (ALL (V : Type*) [ERep V] (W : Type*) [ERep W],
      INPUT x : V ⊕ W,
        gather (fun n v => FIND y : Fin n ⊕ W, Sum.map v id y = x)) := by
  eff_intro' V W x
  eff_destruct! x with [a] [b]
  · eff_apply ap V (fun n v => FIND i : Fin n, v i = a)
    · eff_apply variable_pick; eff
    eff_apply unit
    eff_intro _ _ s
    eff_obtain i hi := s
    eff_use Sum.inl i
    · eff
    · simp [hi]
  · eff_apply unit
    eff_intro _ _
    eff_use Sum.inr b
    · eff
    · rfl

end Gather

namespace DNF

/-- Find a version using only finitely many variables. -/
theorem can_finite :
    Can (ALL (V : Type) [ERep V],
      INPUT d : DNF V, SOME (n : ℕ) (v : Fin n → V) (e : DNF (Fin n)),
        ensureE (e.rename v = d) (getE n ∧ₑ getE v ∧ₑ getE e)) := by
  eff_intro' V d
  eff_obtain n v (k) := Gather.run V (fun n v => FIND e : DNF (Fin n), e.rename v = d)
  · eff_apply Gather.dnf V V Fin (fun _ v => v)
    · eff_apply Gather.variable_pick
    · eff
  eff_obtain e h := k eff_snd eff_snd
  eff_use n
  eff_use v
  eff_use e
  eff_split
  · eff
  · exact h

/-- Find a version using only finitely many variables on the left. -/
theorem can_finite_left :
    Can (ALL (V : Type) [ERep V] (W : Type) [ERep W],
      INPUT d : DNF (V ⊕ W), SOME (n : ℕ) (v : Fin n → V) (e : DNF (Fin n ⊕ W)),
        ensureE (e.rename (Sum.map v id) = d) (getE n ∧ₑ getE v ∧ₑ getE e)) := by
  eff_intro' V W d
  eff_obtain n v (k) := Gather.run V (fun n v =>
    FIND e : DNF (Fin n ⊕ W), e.rename (Sum.map v id) = d)
  · eff_apply Gather.dnf V (V ⊕ W) (fun n => Fin n ⊕ W) (fun _ v => Sum.map v id)
    · eff_apply Gather.variable_sum
    · eff
  eff_obtain e h := k eff_snd eff_snd
  eff_use n
  eff_use v
  eff_use e
  eff_split
  · eff
  · exact h

/-! ## Bridge from effective QE to ordinary QE -/

theorem eliminate [EffQE] {V : Type} (f : DNF (V ⊕ Unit)) :
    ∃ g : DNF V, ∀ x, g.eval x ↔ ∃ y, f.eval (Sum.elim x (fun _ => y)) := by
  -- Apply with the trivial representation (no data about variables needed).
  let : ERep V := ⟨fun _ => idleE⟩
  have truth : Eff (∃ _ : V, True) := by
    by_cases h : ∃ _ : V, True
    · eff_true; exact h
    · eff_false; exact h
  have : Can (enumerate V) := by
    eff_use fun _ _ => True
    eff_split
    · eff_split
      · eff
      · eff_intro _ _ _
        eff_change idleE
        eff
    · simp
  have hf : Eff f := Can.of_enumerate (by eff) f
  obtain ⟨g, h,-⟩ := can_eFind_iff.mp ((((EffQE.elim).spec V).spec inferInstance).input hf)
  exact ⟨g, h⟩

variable {V : Type}

open Geo Geo.SA MvPolynomial

def litEq (p q : MvPolynomial V ℤ) := DNF.conj (lit (p - q) false) (lit (q - p) false)

@[simp] theorem eval_litEq (p q : MvPolynomial V ℤ) (x : V → ℝ) :
    (litEq p q).eval x ↔ p.eval₂ (Int.castRingHom ℝ) x = q.eval₂ (Int.castRingHom ℝ) x := by
  rw [le_antisymm_iff]
  simp [litEq]

@[effect] theorem can_litEq :
    Can (ALL (V : Type) [ERep V], getE (@litEq V)) := by
  unfold litEq
  eff

variable {k : Set ℝ} {T : Type*} [SACoord T]

/-- Write a first-order formula as a DNF, using variables for parameters
and coordinates. -/
theorem of_raw [EffQE] {p : T → Prop} (hp : Raw k p)
    (x : T → V → ℝ)
    (coord : ∀ a, SACoord.isCoord a → ∃ i, ∀ t, x t i = a t)
    (param : ∀ r ∈ k, ∃ i, ∀ t, x t i = r) :
    ∃ f : DNF V, ∀ t, f.eval (x t) ↔ p t := by
  induction hp generalizing V with
  | atom hr ha hb hc =>
    obtain ⟨i, hi⟩ := coord _ ha
    obtain ⟨j, hj⟩ := coord _ hb
    obtain ⟨l, hl⟩ := coord _ hc
    cases hr with
    | eq => exact ⟨litEq (X i) (X j), by simp [hi, hj]⟩
    | lt => exact ⟨lit (X j - X i) true, by simp [hi, hj]⟩
    | add => exact ⟨litEq (X i + X j) (X l), by simp [hi, hj, hl]⟩
    | mul => exact ⟨litEq (X i * X j) (X l), by simp [hi, hj, hl]⟩
    | zero => exact ⟨litEq (X i) 0, by simp [hi]⟩
    | one => exact ⟨litEq (X i) 1, by simp [hi]⟩
    | param r h =>
      obtain ⟨m, hm⟩ := param r h
      exact ⟨litEq (X i) (X m), by simp [hi, hm]⟩
  | and _ _ ih jh =>
    obtain ⟨f, hf⟩ := ih x coord param
    obtain ⟨g, hg⟩ := jh x coord param
    exact ⟨f.conj g, by simp [hf, hg]⟩
  | not _ ih =>
    obtain ⟨f, hf⟩ := ih x coord param
    exact ⟨f.neg, by simp [hf]⟩
  | ex _ ih =>
    obtain ⟨f, hf⟩ := ih (fun z => Sum.elim (x z.1) (fun _ : Unit => z.2))
      (by
        rintro _ (⟨a, h, rfl⟩|⟨a, h, rfl⟩)
        · obtain ⟨i, hi⟩ := coord a h
          exact ⟨Sum.inl i, fun z => hi z.1⟩
        · change a = id at h
          exact ⟨Sum.inr (), by simp [h]⟩)
      (by
        intro r h
        obtain ⟨i, hi⟩ := param r h
        exact ⟨Sum.inl i, fun z => hi z.1⟩)
    obtain ⟨g, hg⟩ := eliminate f
    exact ⟨g, fun t => (hg _).trans (exists_congr fun y => hf (t, y))⟩

theorem to_qf {ι R : Type*} [CommRing R] (d : DNF V)
    (e : R →+* ℝ) (p : V → MvPolynomial ι R) :
    QF e (fun x => d.eval (eval₂Hom e x ∘ p)) := by
  have pos (f : MvPolynomial V ℤ) :
      QF e (fun x => 0 < f.eval₂ (Int.castRingHom ℝ) (eval₂Hom e x ∘ p)) := by
    refine (QF.pos (eval₂ (Int.castRingHom _) p f)).congr (fun x => ?_)
    rw [← show ∀ g, eval₂Hom e x g = eval₂ e x g from fun _ => rfl, eval₂_comp_left]
    rw [Subsingleton.elim ((eval₂Hom e x).comp _) (Int.castRingHom ℝ)]
  have literal (i : Literal V) : QF e (fun x => Test i (eval₂Hom e x ∘ p)) := by
    rcases i with ⟨f, _|_⟩
    · exact (pos f).not.congr (by simp [Test])
    · exact (pos f).congr (by simp [Test])
  have bot : QF e (fun _ : ι → ℝ => False) := (QF.pos 0).congr (by simp)
  have clause (c : Clause V) : QF e (fun x => Sat c (eval₂Hom e x ∘ p)) := by
    induction c with
    | nil => exact bot.not.congr (by simp [Sat])
    | cons i c ih => exact ((literal i).and ih).congr (by simp [Sat, -Prod.forall])
  induction d with
  | nil => exact bot.congr (by simp [eval])
  | cons c d ih =>
    exact ((clause c).not.and ih.not).not.congr (by
      intro x
      rw [not_and_or]
      simp [eval_iff])

theorem raw_qf [EffQE] {ι : Type} {p : (ι → ℝ) → Prop} (hp : Raw k p) :
    QF (Subring.closure k).subtype p := by
  let R := Subring.closure k
  let f : ι ⊕ R → MvPolynomial ι R := Sum.elim X C
  obtain ⟨d, hd⟩ := of_raw hp (fun x => eval₂Hom R.subtype x ∘ f)
    (by
      rintro _ ⟨i, g, h, rfl⟩
      change g = id at h
      exact ⟨Sum.inl i, by simp [h, f]⟩)
    (by
      intro r hr
      exact ⟨Sum.inr ⟨r, Subring.subset_closure hr⟩, by simp [f]⟩)
  exact (d.to_qf R.subtype f).congr hd

theorem assemblyStepQE [EffQE] : Geo.SA.QE := ⟨fun hp => raw_qf hp⟩

end DNF
end OAI.NumberTheory.Transcendence.Effective
