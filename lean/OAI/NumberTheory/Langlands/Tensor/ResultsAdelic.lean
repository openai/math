module

public import OAI.NumberTheory.Langlands.Tensor.TensorAdelic
public import OAI.NumberTheory.Langlands.LocalFieldRealizations
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
import OAI.NumberTheory.Langlands.Tensor.Products
import OAI.NumberTheory.Langlands.Tensor.TopologyContinuity

/-!
# Consolidated adelic comparison statement

P1 Theorem `tensor:adelic`. The formulation exported to most of the
project is in `TensorAdelic` with corollaries in e.g. `Products`.
Here we assemble the theorem in notation even closer to P1.

Use the **same sample** for all scales, defining scaled prices by
`Price.rescale`. The Radon probability distribution is on prices
(the ambient function space cut out by identifications, pointwise
topology, Borel); the support has full measure and its members are
local tensor functionals. Logs with ⊥ for zero tensors. For expectation
formulas we integrate real values, using a default on bottom (which does
not affect the answer for nonzero tensors).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor

open MeasureTheory _root_.NumberField

variable {K X : Type} [Field K] [NumberField K]

/-- Local field choice, with absolute value, at a place. -/
structure Venue (v : Place K) where
  L : Type
  [normed : NormedField L]
  f : K →+* L
  tariff : Tariff L
  abs : ∀ y, tariff.abs y = ‖y‖
  scale : tariff.scale = 1
  realizes : tariff.Realizes v f

attribute [instance] Venue.normed

namespace Venue

/-- Use the completion at any place. -/
def completion (v : Place K) : Venue v where
  L := v.Comp
  f := algebraMap K v.Comp
  tariff := v.compTariff 1 one_pos
  abs _ := v.compTariff_abs ..
  scale := v.compTariff_scale ..
  realizes := v.compTariff_realizes ..

/-- Use algebraic closure of completion at a finite place. -/
def algClosure (v : FinPlace K) : Venue v.toPlace where
  L := AlgClosure v.Comp
  f := (algebraMap v.Comp _).comp (algebraMap K _)
  tariff := .ultra _ 1 one_pos
  abs _ := rfl
  scale := rfl
  realizes := v.algClosure_realizes ..

/-- Use Cp with embedding of choice inducing the place. -/
def cp (v : FinPlace K) (f : K →+* ℂ_[v.p.val]) (hf : ∀ x, ‖f x‖ = v.toPlace.abv x) :
    Venue v.toPlace where
  L := ℂ_[v.p.val]
  f := f
  tariff := .ultra _ 1 one_pos
  abs _ := rfl
  scale := rfl
  realizes := v.cp_realizes f hf ..

end Venue

namespace Price

open Classical in
/-- Functional with Gaussian widths (on any Euclidean apartment).
Includes movement (`Law.move`). -/
structure GaussianLaw [PseudoMetricSpace X] {L : Type} [Field L]
    (p : Price X L) (τ : Tariff L) : Prop extends MetricLaw p τ where
  gaussian : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {i : E → X}, Isometry i →
    ∀ s, p.width τ (Finset.image i s) = meanWidth s

end Price

namespace AdelicComparison

/-- Law at a place, including the individual assertions throughout support. -/
structure Local [PseudoMetricSpace X] [SMul ℝ X]
    (H : Price X K) {v : Place K} (V : Venue v)
    (μ : ProbabilityMeasure (Price X V.L)) : Prop where
  radon : μ.toMeasure.InnerRegular
  compact : IsCompact μ.toMeasure.support
  mass : ∀ᵐ q ∂μ.toMeasure, q ∈ μ.toMeasure.support
  unit : ∀ q ∈ μ.toMeasure.support, q.GaussianLaw V.tariff
  scaled : ∀ q ∈ μ.toMeasure.support, ∀ r (hr : 0 < r),
    (q.rescale r).GaussianLaw (V.tariff.times r hr)
  continuous : ∀ q ∈ μ.toMeasure.support, ∀ r, 0 < r →
    ∀ {α} [Finite α] (A : Format X α), Continuous fun t => wexp ((q.rescale r).eval A t)
  cost : ∀ q ∈ μ.toMeasure.support, ∀ r, 0 < r →
    ∀ {α β} [Finite α] [Finite β] {A : Format X α} {B : Format X β}, A.IsFull →
      ∀ {M a}, H.CostLE A B M a →
        (q.rescale r).CostLE A B (M.map V.f) (a + ↑r * v.tariff.op M)
  bound : ∀ q ∈ μ.toMeasure.support, ∀ r, 0 < r →
    ∀ {α} [Finite α] (A : Format X α) (t : α → K), t ≠ 0 →
      (q.rescale r).eval A (V.f ∘ t) ≤ H.eval A t + ↑(r * v.logF t)
  integrable : ∀ r, 0 < r →
    ∀ {α} [Finite α] (A : Format X α) t,
      Integrable (fun q => ((q.rescale r).eval A t).unbotD 0) μ.toMeasure

end AdelicComparison

/-- Consolidated P1 `tensor:adelic`. Arbitrary number fields. -/
def AdelicComparison : Prop :=
  ∀ (X K : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Field K] [NumberField K],
  ∃ H : Price X K, H.GaussianLaw .trivial ∧ H.Homogeneous ∧
    (∀ g ∈ translations X, H.along g = H) ∧
    ∀ V : ∀ v : Place K, Venue v, ∃ μ : ∀ v, ProbabilityMeasure (Price X (V v).L),
      (∀ v, AdelicComparison.Local H (V v) (μ v) ∧ Price.Stationary (μ v) (translations X)) ∧
      ∀ r, 0 < r → ∀ {α} [Finite α] (A : Format X α) (t : α → K), t ≠ 0 →
        ∃ s ≥ 0, HasSum (fun v : Place K =>
          v.weight *
            ((∫ q : Price X (V v).L,
              ((q.rescale r).eval A ((V v).f ∘ t)).unbotD 0 ∂(μ v)) -
            (H.eval A t).unbotD 0)) s

namespace Price

variable {L : Type}

/-- Specialize to the whole Euclidean space. -/
theorem GaussianLaw.width_eq
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Field L] {p : Price X L} {τ}
    (h : p.GaussianLaw τ) (s) : p.width τ s = meanWidth s := by
  simpa using h.gaussian isometry_id s

variable [PseudoMetricSpace X]

omit [PseudoMetricSpace X] in
theorem WeakLaw.continuous_eval_norm
    [NormedField L] {q : Price X L} {τ} (h : q.WeakLaw τ)
    (hτ : ∀ y, τ.abs y = ‖y‖) {α} [Finite α] (A : Format X α) :
    Continuous fun t => q.eval A t := by
  have hc : Continuous τ.charge := by
    unfold Tariff.charge
    simp_rw [hτ]
    exact (continuous_const_mul_price τ.scale_pos.le).comp
      (continuous_wlog.comp continuous_norm)
  apply continuous_iff_continuousAt.mpr
  intro t
  refine WeakLaw.tendsto (t := id) A tendsto_const_nhds (.of_forall fun _ => h) (fun a => ?_)
  simpa [Function.comp_def] using (hc.comp ((continuous_apply a).sub (continuous_const (y := t a)))).tendsto t

variable [WidthAPI]

theorem MetricLaw.gaussianLaw [Field L] {q : Price X L} {τ}
    (h : q.MetricLaw τ) (hτ : τ.side = 0) : q.GaussianLaw τ where
  toMetricLaw := h
  gaussian hi s := h.width_eq_patch hτ _ convex_univ
    (fun _ _ _ _ => (h.gap_eq ..).trans (hi.dist_eq ..)) s (Set.subset_univ _)

variable {H : Price X K}

omit [NumberField K] in
theorem Compares.gaussianLaw [Field L] {p : Price X L} {τ} {f : K →+* L}
    (h : p.Compares H f τ) (hH : H.MetricLaw .trivial) : p.GaussianLaw τ := by
  rcases τ.side_nonneg.eq_or_lt with hτ | hτ
  · exact h.toMetricLaw.gaussianLaw hτ.symm
  refine ⟨h.toMetricLaw, fun hi s => ?_⟩
  exact (h.width_infinite hτ _).trans ((hH.gaussianLaw rfl).gaussian hi s)

theorem LawCompares.local_draw [SMul ℝ X] {v : Place K} {V : Venue v}
    {μ} (h : LawCompares μ H V.f V.tariff)
    (hH : H.MetricLaw .trivial) (hm : H.Homogeneous)
    (hd : ∀ s : ℝ, 0 < s → ∀ x y : X, dist (s • x) (s • y) = s * dist x y) :
    AdelicComparison.Local H V μ := by
  let := h.innerRegular
  have hc : v.tariff.Compatible V.tariff V.f := by
    have he : v.tariff = v.tariffAt V.tariff.scale V.tariff.scale_pos := by
      simp [V.scale, Place.tariff]
    exact he.symm ▸ V.realizes.compatible
  refine
    { radon := h.innerRegular, compact := h.compact_support, mass := ae_support _
      unit := fun q hq => (h.support q hq).gaussianLaw hH
      scaled := fun q hq _ hr => ((h.support q hq).rescale hm hd hr).gaussianLaw hH
      continuous := fun q hq _ hr _ _ A => continuous_wexp.comp
        (((h.support q hq).rescale hm hd hr).toWeakLaw.continuous_eval_norm
          (by rw [Tariff.times_abs]; exact V.abs) A)
      cost := ?_
      bound := ?_
      integrable := fun _ hr _ _ A t => h.integrable_rescale hr A t }
  · intro q hq r hr _ _ _ _ A B hA M a ha
    rw [← hc.op M, ← V.tariff.times_op r hr]
    exact ((h.support q hq).rescale hm hd hr).cost hH.toWeakLaw hA ha
  · intro q hq r hr _ _ A t ht
    have e := ((h.support q hq).rescale hm hd hr).bound A t
    rwa [Tariff.times_vec,hc.vec, v.tariff_vec ht, ← WithBot.coe_mul] at e

end Price

/-- Obtain the consolidated statement from EuclideanAdelic. -/
theorem EuclideanAdelic.comparison [WidthAPI] (h : EuclideanAdelic) :
    AdelicComparison := by
  intro X K _ _ _ _ _
  have hh : ∀ (A : Type) [Field A] [CharZero A] [Algebra K A] [IsAlgClosure K A],
      ∃ p : Price X A, p.IsAdelic .all (translations X) := by
    intro A _ _ _ ha
    let : Algebra.IsAlgebraic K A := ha.isAlgebraic
    let : IsAlgClosure ℚ A := ⟨ha.isAlgClosed, Algebra.IsAlgebraic.trans ℚ K A⟩
    exact h X A
  obtain ⟨p,hp⟩ := hh (AlgebraicClosure K)
  let j := algebraMap K (AlgebraicClosure K)
  have hH := hp.toMetricLaw.over (Tariff.compatible_trivial j)
  have hm := hp.homogeneous.over j
  refine ⟨p.over j, hH.gaussianLaw rfl, hm, ?_, fun V => ?_⟩
  · intro g hg
    rw [Price.over_along, hp.invariant g hg]
  obtain ⟨μ,hμ⟩ := hp.laws j id Function.injective_id (by intro v; cases v <;> trivial)
    (fun v => (V v).f) (fun v => (V v).tariff) (fun v => (V v).realizes)
  refine ⟨μ, fun v => ⟨(hμ.localLaw v).local_draw hH hm ?_, hμ.stationary v⟩, ?_⟩
  · intro s hs x y
    simp [dist_smul₀, abs_of_pos hs]
  · intro r hr _ _ A t ht
    exact hμ.product hm (fun v => (V v).realizes.1) (fun v => (V v).scale) hr A ht

end OAI.NumberTheory.Langlands.Tensor
