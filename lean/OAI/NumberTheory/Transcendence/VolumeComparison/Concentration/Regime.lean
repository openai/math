module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Deck
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Inequality
public import OAI.NumberTheory.Transcendence.PeriodBounds.Normalization

/-!
# Concentration of volume tests

Statements (*Arithmetic estimates*, H.16, 13.1), both regimes. Epsilon form of uniformity
and of lim-sup-limsup vanishing. Here:
* `b` through nat, B=b+1; `n` log₂ replica number;
* matrices, scores etc. before dividing by the square root of
  replica number;
* sampling place as oriented embedding uniformly within packet,
  drawing the price there, sampling base angles.
* `X` bounds height budget, `δ` lower packet mass,
  `L` lower depth, `A` fixed offset budget (can depend on k,n),
  `N` format bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Concentration

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Puiseux PeriodBounds ExactCosts Real MeasureTheory Filter
open scoped BigOperators EmbeddingLaw OAI.Analysis.Harmonic

/-- Units. -/
structure Bearing where
  level (k : ℝ) (hk : 2 ≤ k) (n b : ℕ) : Level
  spec (k hk n b) :
    (level k hk n b).k = k ∧
    (level k hk n b).lam = (√(b+1 : ℝ))⁻¹ ∧
    (level k hk n b).R = signal k n

/-- Coefficient budget headers, not requiring enlargement to Full.
Per-variable pole clause in base-variable exponents. -/
structure Cap (d : Level) (N X L A : ℝ)
    {J K : Type} [Field K] [NumberField K]
    (e : J → ℕ+) (S : J → ℝ) (s : GrowthBudget K e) : Prop where
  depths : ∀ j, S j ∈ Set.Icc L (N * d.k)
  offset : (∑' v, 𝔼 σ, s.b v σ) ≤ A
  slope : ∀ j, (∑' v, 𝔼 σ, s.h v σ j) ≤ N * X
  pole : ∀ j, (s.m j : ℝ) / (e j : ℕ) ≤ N * (d.R / d.k) / d.lam + A

section
variable {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K] [NumberField K]
variable [Fintype Q] [Fintype C] [Nonempty C] [Fintype J]
variable (n : ℕ) (d : Level) (T : Test M Y Q C J K) (p : Prices K)
  (e : J → ℕ+) (S : J → ℝ)

/-- Common value (in raw units). -/
def common : ℝ :=
  T.target p.bench (RingHom.id K) e d.lam S / (√2)^n

def law : Measure (Palette K d.lam J) :=
  ((FieldComparison.archSheet (p.portion d.lam d.lam_pos)).joint none rfl).prod (hue J)

/-- Packet probability of failure: any lift of the base angles.

Actual measured failure threshold `τ` times k√log(k) / P
(raw units). -/
def Sampled (δ τ P q : ℝ) : Prop :=
  ∀ (packet : Set (K →+* ℂ)), δ ≤ (sky K none).real packet →
    (∀ σ ∈ packet, T.Inert e S σ) →
    let miss : Set (Palette K d.lam J) :=
      {z | z.1.1 ∈ packet ∧ ∃ θ : J → Circle, (∀ j, θ j ^ (e j : ℕ) = z.2 j) ∧
        τ * (d.k * √(log d.k)) / P <
          |T.vol (.tinted z.1.1 e S θ) (fun c => exp (T.score c / d.lam)) z.1.2 / (√2)^n
            - common n d T p e S|}
    MeasurableSet miss ∧
    (law d p).real miss / ((sky K none).real packet) ≤ q
end

/-- Holds at fixed k, for all replica numbers, mesh and offset
budget, for all sufficiently large B, for all volume tests under
the headers. Uniform also in P ≥ 1 up to PMax. The deterministic
assertion applies irrespective of PMax, δ or probabilistic tolerances.
-/
def Concentrates (D : Bearing) (k : ℝ) (hk : 2 ≤ k) (N C₀ X L δ τ q PMax : ℝ) : Prop :=
  ∀ (n : ℕ) (J : Type) [Fintype J] (e : J → ℕ+) (A : ℝ),
    ∀ᶠ b : ℕ in atTop,
    let d := D.level k hk n b
    ∀ (K : Type) [Field K] [NumberField K] (S : J → ℝ) (s : GrowthBudget K e),
      Cap d N X L A e S s →
      ∀ {M Y Q C} [Fintype Q] [Fintype C] [Nonempty C] (T : Test M Y Q C J K),
        T.Format d N → s.Holds (stitch M Y T.block) →
        ∀ p : Prices K,
          |common n d T p e S| ≤ C₀ * (k * √(log k)) ∧
          ∀ P ∈ Set.Icc 1 PMax, Sampled n d T p e S δ τ P q

structure Regimes (D : Bearing) (N C₀ : ℝ) : Prop where
  /-- Deterministic assertion for all k (PMax=0 = no probability part). -/
  fixed (k : ℝ) (hk : 2 ≤ k) (X L : ℝ) :
    1 ≤ X → 0 < L → L ≤ N*k →
    Concentrates D k hk N C₀ X L 1 1 1 0
  /-- Height regime, one unit pump. In particular along any filter
  with X/(δL) tending to zero; even no requirement k→∞. -/
  height (T ε q : ℝ) :
    0 < T → 0 < ε → 0 < q →
    ∃ r : ℝ, 0 < r ∧
      ∀ k (hk : 2 ≤ k) X L δ, 1 ≤ X → 0 < L → L ≤ N*k → 0 < δ →
        X / (δ*L) ≤ r →
        Concentrates D k hk N C₀ X L δ (ε*T/√2) q 1
  /-- Power regime, with pump. β here stands for β₋. -/
  power (α β τ q : ℝ) :
    1 + α < 2*β → 0 < τ → 0 < q →
    ∀ᶠ k : ℝ in atTop,
      ∀ (hk : 2 ≤ k) X L δ, 1 ≤ X → k^β/N ≤ L → L ≤ N*k → 0 < δ →
        X ≤ N*k^α*δ →
        Concentrates D k hk N C₀ X L δ τ q (N*k/L)

/-- Concentration of volume tests. -/
def Both : Prop :=
  ∃ D : Bearing, ∀ N : ℝ, 1 ≤ N → ∃ C₀, Regimes D N C₀

end OAI.NumberTheory.Transcendence.VolumeComparison.Concentration
