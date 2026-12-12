module

public import OAI.NumberTheory.Transcendence.TensorRate.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors

/-!
# Interfaces for rates

* `PriceCorrespondence` ordinary spectra identification. In particular
  outside number fields: the dual ticket formalism of TensorPrice gives
  exactly rates.
* `PriceHull` joint convexity & CAT hull on TensorPrice prices.
* `LabelCopyBound` copying on TensorPrice prices (infinite fields).
* `Recession` dilation limits on a flat.
* `RankLine` existence of the line for TensorPrice prices.

These don't depend on knowing existence of flat prices above dimension 1.
(This matters for one application.)

Also:

* `ProfileSpan` identifies with an earlier plane convention.
* `Planar` existence of floor price.

For more API on TensorPrice prices also try TensorPrice.Labels onwards. In
particular, if trying *not* to invoke existence of the plane, don't
use TensorPrice.Laws (which includes the plane);
e.g., TensorPrice.AsymptoticOrder.of_prices instead of Laws.compare.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- Ordinary prices: TensorPrice.Prices give rates; no difference at
all outside number fields. Can even extend rates to such fields. -/
class PriceCorrespondence : Prop where
  rates {K S : Type} [Field K] (p : Price K S) : IsRates (p : Obj K S → ℝ)

  price {K S : Type} [Field K] (h : ¬ NumberField K) (p : Rates K S) :
    IsPrice (p : Obj K S → ℝ)

  lift {K F S : Type} [Field K] [Field F] (σ : K →+* F)
    (h : ¬ NumberField F) (p : Rates K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x

  base {K F S : Type} [Field K] [Field F] (σ : K →+* F) (p : Rates F S) :
    IsRates (fun x => p (Obj.base σ x))

  pull {K S T : Type} [Field K] (p : Rates K T) (f : S → T) :
    IsRates (fun x => p (Obj.map f x))

  direct {K S X I J : Type} [Field K] [Finite X] [Finite I] [Nonempty I] [Fintype J]
    (p : Price K S)
    (L : Layout S X) (t : J → X → K) (g : I → S)
    (supp : L.supp ⊆ Set.range g)
    (read : ∀ i, Reads L t (g i)) :
    SoftEq (p.width g) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj)

/-- CAT(0) geometry. -/
class PriceHull : Prop where
  hull {K S : Type} [Field K] (p : Price K S) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompleteSpace T)
      (_ : CAT.Space T) (q : Price K T) (f : S → T),
      q.d = dist ∧ q.pull f = p

  joint {K S T : Type} [Field K] (p : Price K T)
    (x : Obj K S) (f g h : S → T) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, p.d (f i) (h i) ≤ t * p.d (f i) (g i))
    (hg : ∀ i, p.d (h i) (g i) ≤ (1 - t) * p.d (f i) (g i)) :
    p (Obj.map h x) ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

/-- Copy cost. -/
class LabelCopyBound : Prop where
  copy {K S X J A B : Type} [Field K] [Infinite K]
    [Finite X] [Fintype J] [Nonempty J] [Finite A] [Finite B] [Nonempty A]
    (p : Price K S)
    (L : Layout S X) (t : J → X → K) (a : A → S) (b : B → S)
    (read : ∀ i, Reads L t (a i)) :
    p (stamp L t b).obj ≤ p (Raw.of L (∑ j, t j)).obj +
      (p.width (Sum.elim a b) - p.width a) * bits J

open Filter Topology

/-- Translation and dilation. -/
class Recession : Prop where
  translate {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) (v : E) (x : Obj K E) :
    p (Obj.map (· + v) x) = p x
  ratio {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) (x : Obj K E) :
    MonotoneOn (fun r : ℝ => p (Obj.map (r • ·) x) / r) (Set.Ioi 0)
  up {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) :
    ∃ q : Price K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, p x ≤ q x) ∧
      ∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) atTop (𝓝 (q x))
  down {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) :
    ∃ q : Price K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, q x ≤ p x) ∧
      ∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) (𝓝[>] 0) (𝓝 (q x))

class RankLine : Prop where
  line (K : Type) [Field K] : ∃ p : Price K ℝ, p.d = dist

/-- Plane calibration. -/
class ProfileSpan : Prop where
  price (v : Flat.Profile) (hv : v.Tight) :
    ∃ p : Price ℂ Plane, p.d = dist ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ),
        p.ρ (Raw.of L t).obj = v.ρ L t
  profile (p : Price ℂ Plane) (hd : p.d = dist) :
    ∃ v : Flat.Profile, v.Tight ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ),
        p.ρ (Raw.of L t).obj = v.ρ L t

  restrict {K : Type} [Field K] (σ : K →+* ℂ)
    (v : Flat.Profile) (hv : v.Tight) (hc : OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic v) :
    ∃ p, Exact p ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → K),
        p (Raw.of L t).obj = Real.log (v.ρ L (σ ∘ t))
  extend {K : Type} [Field K] (σ : K →+* ℂ)
    (p : Obj K Plane → ℝ) (h : Exact p) :
    ∃ v : Flat.Profile, v.Tight ∧ OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic v ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → K),
        p (Raw.of L t).obj = Real.log (v.ρ L (σ ∘ t))

  nats {K : Type} [Field K] (p : Price K Plane)
    (h : p.d = dist) (hc : ConeRates (p : Obj K Plane → ℝ)) :
    Exact (fun x => p x * Real.log 2)

class Planar : Prop where
  plane (K : Type) [Field K] [NumberField K] : ∃ p : Price K Plane, MinimalPrice p

end OAI.NumberTheory.Transcendence.TensorRate
