module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Instrument
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Sampling
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Filter Topology
open scoped RankMetric
open scoped NNReal

variable {ι : Type} (θ : ι → ℝ≥0)

/-- Condition indices. -/
abbrev Charge (n : ℕ) :=
  Σ i : ι, Fin ⌊(θ i : ℝ) * (n : ℝ) ^ 2⌋₊

/-- Draw positions for the conditions. -/
structure Draw (T : Type) {ι : Type} (θ : ι → ℝ≥0) where
  n : ℕ
  pos : Charge θ n → T

/-- Total condition rate. -/
def load [Fintype ι] : ℝ := ∑ i, (θ i : ℝ)

namespace Draw
variable {θ} {T L : Type}

/-- Uncharged point. -/
def Free (d : Draw T θ) (x : T) : Prop :=
  ∀ j, d.pos j ≠ x

variable [CompleteLattice L]

/-- Cut assignment at charged points. -/
def pin (d : Draw T θ) (F : ι → L) (x : T) : L :=
  ⨅ (j : Charge θ d.n) (_ : d.pos j = x), F j.1

theorem pin_pos {d : Draw T θ} (h : Function.Injective d.pos) (F : ι → L) (j : Charge θ d.n) :
    d.pin F (d.pos j) = F j.1 := by
  simp [pin, h.eq_iff]

theorem pin_pos_le (d : Draw T θ) (F : ι → L) (j : Charge θ d.n) :
    d.pin F (d.pos j) ≤ F j.1 :=
  by exact iInf₂_le_of_le j rfl le_rfl

theorem pin_free {d : Draw T θ} {x : T} (h : d.Free x) (F : ι → L) :
    d.pin F x = ⊤ := by
  simp [pin, h _]

end Draw

section Tilt

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [Fintype ι]

def tilt (F : ι → L) : Degree L :=
  ∑ i, θ i • Degree.cut (F i)

theorem tilt_apply (F : ι → L) (a : L) :
    tilt θ F a = (↑(∑ i, (θ i : ℝ) * rk (a ⊓ F i)) : EReal) := by
  classical
  unfold tilt
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp [h, ih]

end Tilt

/-- An exceptional configuration with uniformly finite fibers in some direction. -/
structure Wall (J T : Type) where
  bad : (J → T) → Prop
  sparse : ∃ j : J, ∃ c : ℕ, ∀ (x : J → T) (S : Finset T),
    (∀ t ∈ S, bad (set x j t)) → S.card ≤ c

/-- Total condition rate, minus strike, times squared probe multiplier. -/
def target [Fintype ι] (t : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (load θ - t)

section Sampling

variable {T L : Type} {H : ℕ → Type}
  [CompleteLattice L] [Ranked L] [CutOK L] [AddCommGroup T]

/-- Probe hypotheses for random evaluation as multiplier n varies. -/
structure Probes (I : (n : ℕ) → Instrument T L (H n)) (D : Degree L) : Prop where
  eventually_good : ∀ᶠ n in atTop, (I n).Good
  eventually_degree : ∀ᶠ n in atTop, (I n).degree = ((n : ℝ≥0) ^ 2) • D

/-- Laws for a sampling filter U. Draw positions avoid any finite list of walls;
also arbitrary polynomially many (predetermined) vector shifts preserve events of
high probability jointly. For valid section instruments on T testing cuts in
a fixed lattice with square scaling of degree, evaluate with conditions pinned
to these positions. Section rank at strike t converges (after rescaling) to profit,
and evaluation images at any uncharged points asymptotically nest with
optimizers for nearby strikes. Uniform bounds over twists, including shifts of twist
rate (the rank estimate then includes a drift term).
-/
structure Sampling [Fintype ι] (U : Filter (Draw T θ)) : Prop where
  map : U.map Draw.n = atTop
  injective : ∀ᶠ d : Draw T θ in U, Function.Injective d.pos
  avoids (W : (n : ℕ) → Finset (Wall (Charge θ n) T)) :
    ∀ᶠ d : Draw T θ in U, ∀ w ∈ W d.n, ¬ w.bad d.pos
  shifts (S : (n : ℕ) → Finset (Charge θ n → T))
      (hS : ∃ k : ℕ, ∀ᶠ n in atTop, (S n).card ≤ n ^ k)
      {P : Draw T θ → Prop} (hP : ∀ᶠ d : Draw T θ in U, P d) :
    ∀ᶠ d : Draw T θ in U, ∀ s ∈ S d.n, P ⟨d.n, d.pos + s⟩
  mass {L : Type} {H : ℕ → Type} [CompleteLattice L] [Ranked L] [CutOK L]
      {I : (n : ℕ) → Instrument T L (H n)} {D : Degree L}
      (hI : Probes I D) (F : ι → L) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : Draw T θ in U, ∀ h,
      |(I d.n).mass h (d.pin F) - (d.n : ℝ) ^ 2 * (D + tilt θ F).profit t| ≤
        (d.n : ℝ) ^ 2 * ε + |((I d.n).wt h : ℝ) - target θ t d.n| * rk (⊤ : L)
  reads {L : Type} {H : ℕ → Type} [CompleteLattice L] [Ranked L] [CutOK L]
      {I : (n : ℕ) → Instrument T L (H n)} {D : Degree L}
      (hI : Probes I D) (F : ι → L) {t : ℝ} {a : L}
      (ha : (D + tilt θ F).net t a = ↑((D + tilt θ F).profit t))
      {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ d : Draw T θ in U, ∀ h x,
      let b := (I d.n).read h (d.pin F) x
      (((I d.n).wt h : ℝ) ≤ target θ t d.n - (d.n : ℝ) ^ 2 * δ →
        rk b - rk (b ⊓ a) ≤ ε) ∧
      (target θ t d.n + (d.n : ℝ) ^ 2 * δ ≤ ((I d.n).wt h : ℝ) →
        d.Free x → rk a - rk (b ⊓ a) ≤ ε)

end Sampling
