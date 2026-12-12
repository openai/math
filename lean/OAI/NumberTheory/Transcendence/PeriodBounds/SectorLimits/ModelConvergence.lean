module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Thermal
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Site
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ArithmeticData
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Cold model convergence

*Arithmetic estimates* App B.7; *p-adic Schanuel* §7.3. Auxiliary charge at ∞.
Quantitative scored-cost comparison. Prices (per tensor),
and volumes (after hub-price subtraction;
full row rank, i.e. the matrix is right invertible).

Also the convergence in probability, even conditioning on
a fixed positive-probability set of embeddings. And simultaneous
realization of **all** these limits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

open ExactCosts EmbeddingLaw Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped ProbabilityTheory
attribute [local instance] Arith.primes_fact

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {S : Set RPlace}

abbrev ArchEmbedding (K : Type) [Field K] := K →+* completedAt none
abbrev PositiveTemperature := {t : ℝ // 0 < t}
abbrev EmbeddingPrice (K : Type) [Field K] (t : PositiveTemperature) := ArchEmbedding K × Warm none t.val

/-- Fraction of the sky to keep at ∞ (all; one embedding in *Arithmetic estimates*; cylinder; ...). -/
structure EvaluationWindow (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] where
  window : Set (ArchEmbedding K)
  measurable : MeasurableSet window
  pos : sky K none window ≠ 0

-- Once specialized, completedAt reduces.
lemma sight_sky : IsProbabilityMeasure (sky K none) := by generalize none = v; infer_instance
attribute [local instance] sight_sky

def EvaluationWindow.full (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] : EvaluationWindow K :=
  ⟨Set.univ, MeasurableSet.univ, by simp⟩

def EvaluationWindow.mass (e : EvaluationWindow K) : ℝ := (sky K none).real e.window

lemma EvaluationWindow.mass_pos (e : EvaluationWindow K) : 0 < e.mass :=
  ENNReal.toReal_pos e.pos (measure_ne_top _ _)

lemma EvaluationWindow.mass_full : (EvaluationWindow.full K).mass = 1 := by simp [EvaluationWindow.mass, EvaluationWindow.full]

lemma has_arch (D : Roof K S) : none ∈ S := (D.sheet _ zero_lt_one).arch

abbrev marg (D : Roof K S) (t : PositiveTemperature) : Measure (EmbeddingPrice K t) :=
  (D.sheet _ t.2).joint none (has_arch D)

def watch (D : Roof K S) (e : EvaluationWindow K) (t : PositiveTemperature) : Measure (EmbeddingPrice K t) :=
  (marg D t)[| Prod.fst ⁻¹' e.window]

def valid (D : Roof K S) (t : PositiveTemperature) (z : EmbeddingPrice K t) : Prop :=
  z.2 ∈ ((D.sheet _ t.2).law none (has_arch D) z.1).support

def Likely (D : Roof K S) (e : EvaluationWindow K) (p : ∀ t, EmbeddingPrice K t → Prop) : Prop :=
  Tendsto (fun t => watch D e t {z | ¬ p t z})
    (comap Subtype.val (𝓝 0)) (𝓝 0)

structure Scope (D : Roof K S) (e : EvaluationWindow K) where
  ι : Type
  U : Ultrafilter ι
  spark : ι → PositiveTemperature
  sample : ∀ i, EmbeddingPrice K (spark i)
  dying : Tendsto (fun i => (spark i).val) U (𝓝 0)
  inside (i) : (sample i).1 ∈ e.window
  legal (i) : valid D _ (sample i)
  retains (p : ∀ t, EmbeddingPrice K t → Prop) (hp : Likely D e p) :
    ∀ᶠ i in U, p _ (sample i)

structure Tracks (D : Roof K S) (target : ℝ) (f : ∀ t, EmbeddingPrice K t → ℝ) (C : ℝ) : Prop where
  cap_nonneg : 0 ≤ C
  meas (t) : Measurable (f t)
  integ (e : EvaluationWindow K) (t) : Integrable (f t) (watch D e t)
  upper (t z) (hz : valid D t z) : f t z ≤ target + t.val * C
  lower (t) : target - t.val * C ≤ ∫ z, f t z ∂(marg D t)
  lower_cond (e : EvaluationWindow K) (t) :
    target - t.val * (2 * C / e.mass) ≤ ∫ z, f t z ∂(watch D e t)
  tends_in_prob (e : EvaluationWindow K) (ε : ℝ) (h : 0 < ε) :
    Likely D e (fun t z => |f t z - target| < ε)
  simultaneous {e : EvaluationWindow K} (d : Scope D e) :
    Tendsto (fun i => f _ (d.sample i)) d.U (𝓝 target)

section

variable {X : Type} [Fintype X]

/-- Max at infinity; weighted sums elsewhere. -/
def shade (T : X → K) (v : RPlace) (σ : K →+* completedAt v) :=
  max (Real.log (size v (σ ∘ T))) 0

def heightAt (T : X → K) (v : RPlace) : ℝ :=
  if v = none then ⨆ σ, shade T v σ else ∫ σ, shade T v σ ∂(sky K v)

def height (T : X → K) : ℝ := ∑' v, heightAt T v

variable [Nonempty X]

def price (D : Roof K S) (L : Layout Plane X) (T : X → K) (s : X → ℝ) :=
  fee D.bench.z L (D.bench.incl ∘ T) s

def ask (L : Layout Plane X) (T : X → K) (s : X → ℝ)
    (t : PositiveTemperature) (z : EmbeddingPrice K t) :=
  z.2.log L (weigh t.val (z.1 ∘ T) s)

end

def ScorePair {X : Type} (m : PortLayout) (s : X × m.port → ℝ) : Prop :=
  ∃ (r : X → ℝ) (a : m.port → ℝ), IsScore m.net a ∧ ∀ i j, s (i,j) = r i + a j

section

variable (D : Roof K S)
  {X : Type} [Fintype X] [Nonempty X] (m : PortLayout) (T : Matrix X m.port K)
  (s : X × m.port → ℝ) (side : Side)

def coldHeight (h : ℝ) : ℝ :=
  price D (m.scene (side.hub h) X) (vec T) s - h * Real.log (Fintype.card X)

def hotHeight (t : PositiveTemperature) (z : EmbeddingPrice K t) (h : ℝ) : ℝ :=
  ask (m.scene (side.hub h) X) (vec T) s t z -
    (h + t.val/2) * Real.log (Fintype.card X)

def coldVol : ℝ :=
  ⨅ h, coldHeight D m T s side h

def hotVol (t : PositiveTemperature) (z : EmbeddingPrice K t) : ℝ :=
  ⨅ h, hotHeight m T s side t z h

structure Snapshot : Prop where
  scaled_split [DecidableEq X] (t : PositiveTemperature) (σ : ArchEmbedding K) :
    let w := weigh t.val (σ ∘ vec T) s
    ∃ M : Matrix m.port X ℂ, Matrix.of (fun i j => w (i,j)) * M = 1
  cold_anti : Antitone (coldHeight D m T s side)
  cold_limit : Tendsto (coldHeight D m T s side) atTop (𝓝 (coldVol D m T s side))
  hot_anti (t z) : Antitone (hotHeight m T s side t z)
  hot_limit (t z) : Tendsto (hotHeight m T s side t z) atTop (𝓝 (hotVol m T s side t z))
  tracks : Tracks D (coldVol D m T s side) (hotVol m T s side)
    (height (vec T) + 1/2 * Real.log (Fintype.card X))

end

structure Panorama (D : Roof K S) : Prop where
  watch_full (t) : watch D (EvaluationWindow.full K) t = marg D t
  watch_prob (e t) : IsProbabilityMeasure (watch D e t)
  watch_valid (e t) : ∀ᵐ z ∂watch D e t, valid D t z
  scope (e) : Nonempty (Scope D e)
  together (e) {ι : Type} [Finite ι] (p : ι → ∀ t, EmbeddingPrice K t → Prop)
      (hp : ∀ i, Likely D e (p i)) : Likely D e (fun t z => ∀ i, p i t z)
  unweighted {X : Type} [Fintype X] [Nonempty X]
      (L : Layout Plane X) (T : X → K) (hT : T ≠ 0) (n : ℕ)
      (x : (Fin n → X) → K) (hx : ∀ i, x i = 0 ∨ x i = tpow T n i) (hne : x ≠ 0)
      (t : PositiveTemperature) :
    D.bench.log (L.pow n) x - t.val * n * height T ≤
      (D.sheet _ t.2).mean none (has_arch D) (L.pow n) x
  prices {X : Type} [Fintype X] [Nonempty X]
      (L : Layout Plane X) (T : X → K) (hT : T ≠ 0) (s : X → ℝ) (hs : IsScore L s) :
    Tracks D (price D L T s) (ask L T s) (height T)
  volumes {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
      (m : PortLayout) (T : Matrix X m.port K) (hsplit : ∃ R : Matrix m.port X K, T * R = 1)
      (s) (hs : ScorePair m s) (side : Side) :
    Snapshot D m T s side

structure HeightSummation (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {X : Type} [Fintype X] (T : X → K) : Prop where
  finite : (Function.support (heightAt T)).Finite
  finite_tests (v) : (Set.range (shade T v)).Finite
  integrable (v) : Integrable (shade T v) (sky K v)
  stable {E : Type} [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E]
      (ι : K →+* E) :
    height (ι ∘ T) = height T
  sector_bound (n : ℕ) (x : (Fin n → X) → K)
      (hx : ∀ i, x i = 0 ∨ x i = tpow T n i) :
    height x ≤ n * height T

structure SectorLimitLaws : Prop where
  panorama {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {S : Set RPlace} (D : Roof K S) : Panorama D
  stature {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {X : Type} [Fintype X] [Nonempty X] (T : X → K) (hT : T ≠ 0) : HeightSummation K T
  fixed {K : Type} [Field K] [NumberField K] {S : Set RPlace}
    (D : Roof K S) (σ : ArchEmbedding K) :
    ∃ e : EvaluationWindow K, e.window = {σ} ∧ ∀ t,
      watch D e t = (((D.sheet _ t.2).law none (has_arch D)) σ).map (Prod.mk σ)

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
