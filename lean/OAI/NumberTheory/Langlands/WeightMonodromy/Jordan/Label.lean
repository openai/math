module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Board
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Concrete label plans for Jordan two-scale incidence

API to invoke `DD`, with arithmetic labels as in P7 Jordan, FS:entropy:labels.
See also `Board` (abstract requests). We permit the consumer to specify the
needed sides. The consumer can also use arbitrary types of orbit names, which
just have to respect inertia within any one high side.

The main interface is `Admits`, a proposition parameterized by the desired
conclusion (for us, existence of DD layouts). The conclusion then holds at
every sufficiently large stage on *any* plan satisfying the validity conditions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label

/-- Coarse field (fixed across stages). -/
structure Base where
  K : GField
  v : FinPlace K
  excl : Finset Nat.Primes

abbrev Base.p (b : Base) : Nat.Primes := b.v.p

/-- Requirement: more than one D orbit. -/
def Base.Valid (b : Base) : Prop := b.v.decomp ℚ ≠ ⊤

/-- Each high side selects at most one label per D orbit on the coarse field. -/
def Base.Section (b : Base) (S : Finset b.K.G) : Prop :=
  S.Nonempty ∧ ∀ g ∈ S, ∀ g' ∈ S, g' * g⁻¹ ∈ b.v.decomp ℚ → g = g'

/-- Selecting at least one on every D orbit. -/
def Base.Full (b : Base) (S : Finset b.K.G) : Prop :=
  ∀ g : b.K.G, ∃ g' ∈ S, g' * g⁻¹ ∈ b.v.decomp ℚ

/-- One scale at one stage. -/
structure FieldAt (b : Base) where
  K : GField
  le : b.K ≤ K
  v : FinPlace K
  res_v : v.restrict (GField.incl le) = b.v

variable {b : Base}

abbrev FieldAt.res (s : FieldAt b) : s.K.G →* b.K.G := GField.res s.le

/-- Hypotheses for a scale of size `t`. -/
structure FieldAt.Valid (s : FieldAt b) (t : ℕ) : Prop where
  log_degree : Real.log s.K.d ≤ (t : ℝ)^2
  log_rd : Real.log (NumberField.rootDiscr s.K) ≤ (t : ℝ)^2
  unram (w : FinPlace ℚ) : w.p ∉ b.excl → w.Unram s.K
  tame : ¬ b.p.val ∣ Nat.card ↥(s.v.inertia ℚ ⊓ s.res.ker : Subgroup s.K.G)

/-- Critical shift index; a fixed large multiple of log₂ t. -/
def critical (D t : ℕ) : ℕ := D * Nat.log 2 t

/-- Select the label sides and orbit name systems to be used. -/
structure Plan (s : FieldAt b) where
  Low : Type
  High : Type
  [finite_high : Finite High]
  low : Low → b.K.G
  j : High → ℕ
  set : High → Finset b.K.G
  Late : High → Prop
  O : High → Type
  [finite_o (h) : Finite (O h)]
  orb (h) : {g : s.K.G // s.res g ∈ set h} → O h

attribute [instance] Plan.finite_high Plan.finite_o

variable {s : FieldAt b}

abbrev Plan.H (P : Plan s) (h : P.High) := {g : s.K.G // s.res g ∈ P.set h}

abbrev Plan.L (P : Plan s) (l : P.Low) := {g : s.K.G // s.res g = P.low l}

/-- Hypotheses for a stage plan (`D` fixed across scales). -/
structure Plan.Valid (P : Plan s) (D t : ℕ) : Prop where
  selector (h) : b.Section (P.set h)
  critical_side (h) : ¬ P.Late h → P.j h = critical D t ∧ (P.set h).card = 1
  late_side (h) : P.Late h → 2 * critical D t ≤ P.j h ∧ P.j h ≤ t^2
  orbit (h) (g g' : P.H h) :
    g'.1 * g.1⁻¹ ∈ s.v.inertia ℚ → P.orb h g = P.orb h g'

/-- Arithmetic Frobenius shift. -/
def Shifts (s : FieldAt b) (j j' : ℕ) (σ : s.K.G) : Prop :=
  σ * ((s.v.arFrob ℚ)^((j' : ℤ) - j))⁻¹ ∈ s.v.inertia ℚ

/-- Upper edge bound constant. -/
def Base.factor (b : Base) : ℕ := 2 * b.p.val ^ (b.v.inertiaDeg ℚ)

namespace Plan

variable (P : Plan s)

/-- Required label matches. -/
def Match (h h' : P.High) (f : P.O h → P.O h') : Prop :=
  ∃ σ : s.K.G, Shifts s (P.j h) (P.j h') σ ∧
    (∀ g, g ∈ P.set h ↔ s.res σ * g ∈ P.set h') ∧
    ∀ (g : P.H h) (g' : P.H h'), g'.1 = σ * g.1 → f (P.orb h g) = P.orb h' g'

/-- Permitted edges. -/
def Edge (l h) (x : P.L l) (y : P.H h) : Prop :=
  ∃ w : FinPlace s.K, w.p ∉ b.excl ∧
    b.p.val ^ (P.j h) ≤ w.p.val ∧ w.p.val ≤ b.factor * b.p.val ^ (P.j h) ∧
    y.1 = w.arFrob ℚ * x.1

/-- As a board. -/
@[implicit_reducible] def board : Board where
  Low := P.Low
  High := P.High
  Late := P.Late
  L := P.L
  H := P.H
  O := P.O
  orb := P.orb
  Match := P.Match
  Edge := P.Edge

variable {B : FieldAt b} (Q : Plan B) (le : s.K ≤ B.K)

/-- Cross-scale low matches. -/
def MatchLow (l l') (f : Q.L l → P.L l') : Prop :=
  Q.low l = P.low l' ∧ ∀ x, (f x).1 = GField.res le x.1

/-- Cross-scale later matches. Require *full* selectors in this case only. -/
def MatchLate (h h') (f : Q.O h → P.O h') : Prop :=
  b.Full (Q.set h) ∧ b.Full (P.set h') ∧
    ∃ σ : s.K.G, Shifts s (Q.j h) (P.j h') σ ∧
      (∀ g, g ∈ Q.set h ↔ s.res σ * g ∈ P.set h') ∧
      ∀ (g : Q.H h) (g' : P.H h'), g'.1 = σ * GField.res le g.1 →
        f (Q.orb h g) = P.orb h' g'

@[implicit_reducible] def link : Link P.board Q.board where
  MatchLow := P.MatchLow Q le
  MatchLate := P.MatchLate Q le

end Plan

/-- Interface to the existence theorem. (`D` absolute.) -/
def Admits (Permit : ℕ → {s B : Board} → Link s B → Prop) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ (b : Base), b.Valid →
    ∃ N : ℕ, ∀ n ≥ N, ∀ (s B : FieldAt b), s.Valid n → B.Valid (2^n) →
      ∀ (le : s.K ≤ B.K), B.v.restrict (GField.incl le) = s.v →
        ∀ (P : Plan s) (Q : Plan B), P.Valid D n → Q.Valid D (2^n) →
          Permit n (P.link Q le)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label
