module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.Yamabe.Localization.SignFields
public import OAI.Yamabe.Localization.TransitionEstimate
import OAI.Yamabe.Manifolds.Space.Local

namespace OAI

/-!
# Combining the integral inequalities

A small algebra lemma to keep coefficient manipulations separate from
the geometry.
-/

noncomputable section

namespace Yamabe.Localization.Sign
open MeasureTheory

variable {X : Type} [MeasurableSpace X]
variable {μ : Measure X} {C L ε e : ℝ}

/-- G,D,K,R are the energy densities; d is the dark marker.
s is squared label signal. T,F are error costs for label and alert profiles,
respectively (before multiplying by L). W is ramp-weighted quartic alert. -/
public structure Costs (μ : Measure X) (C L ε e : ℝ) (G D K R d s T F W : X → ℝ) :
    Prop where
  iG : Integrable G μ
  iD : Integrable D μ
  iK : Integrable K μ
  iR : Integrable R μ
  integratedCutoffError : Integrable d μ
  isq : Integrable s μ
  iT : Integrable T μ
  iF : Integrable F μ
  iW : Integrable W μ
  G_nonneg (x) : 0 ≤ G x
  T_nonneg (x) : 0 ≤ T x
  F_nonneg (x) : 0 ≤ F x
  rough (x) : R x ≤ L * G x
  transition (x) : R x ≤ L * W x
  orbitCutoff (x) : F x ≤ G x + K x
  prop (x) : G x ≤ L * (T x + s x)
  label (x) : T x ≤ D x + K x + d x
  hardy : (∫ x, L * T x ∂μ) ≤ ε →
    (∫ x, s x ∂μ) ≤ C * ∫ x, L * T x ∂μ
  sobolev : (∫ x, W x ∂μ) ≤ e / ε * (∫ x, L * F x ∂μ)^2

variable {G D K R d s T F W : X → ℝ}

lemma integral_scaled {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ x, f x ≤ L * g x) :
    (∫ x, f x ∂μ) ≤ L * ∫ x, g x ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono hf (hg.const_mul _) h

local notation "∫[" f "]" => ∫ x, f x ∂μ

lemma transition_mass (h : Costs μ C L ε e G D K R d s T F W) {B : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (he : 0 ≤ e) (hB : L^3 ≤ B) :
    ∫[R] ≤ B * (e / ε) * (∫[G] + ∫[K])^2 := by
  have hf0 : 0 ≤ ∫[F] := integral_nonneg h.F_nonneg
  have hf : ∫[F] ≤ ∫[G] + ∫[K] := by
    rw [← integral_add h.iG h.iK]
    exact integral_mono h.iF (h.iG.add h.iK) h.orbitCutoff
  have hw := h.sobolev
  rw [integral_const_mul] at hw
  calc
    _ ≤ L * ∫[W] := integral_scaled h.iR h.iW h.transition
    _ ≤ L * (e / ε * (L * ∫[F])^2) := mul_le_mul_of_nonneg_left hw hL
    _ = L^3 * (e / ε) * ∫[F]^2 := by ring
    _ ≤ L^3 * (e / ε) * (∫[G] + ∫[K])^2 := by gcongr
    _ ≤ _ := by gcongr

lemma label_mass (h : Costs μ C L ε e G D K R d s T F W) {B : ℝ}
    (hL : 0 < L) (hLB : L ≤ B) (hB : L * (1 + C * L) ≤ B)
    (hsmall : ∫[D] + ∫[K] + ∫[d] ≤ ε / B) :
    ∫[G] ≤ B * (∫[D] + ∫[K] + ∫[d]) := by
  have ht0 : 0 ≤ ∫[T] := integral_nonneg h.T_nonneg
  have ht : ∫[T] ≤ ∫[D] + ∫[K] + ∫[d] := by
    have hDK : Integrable (fun x => D x + K x) μ := h.iD.add h.iK
    rw [← integral_add h.iD h.iK, ← integral_add hDK h.integratedCutoffError]
    exact integral_mono h.iT ((h.iD.add h.iK).add h.integratedCutoffError) h.label
  have hs : ∫[s] ≤ C * (L * ∫[T]) := by
    rw [← integral_const_mul]
    apply h.hardy
    rw [integral_const_mul, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left hLB ht0)
      ((le_div_iff₀ (hL.trans_le hLB)).mp (ht.trans hsmall))
  calc
    _ ≤ L * (∫[T] + ∫[s]) := by
      rw [← integral_add h.iT h.isq]
      exact integral_scaled h.iG (h.iT.add h.isq) h.prop
    _ ≤ L * (∫[T] + C * (L * ∫[T])) := by gcongr
    _ = L * (1 + C * L) * ∫[T] := by ring
    _ ≤ _ := by
      exact mul_le_mul hB ht ht0 ((le_of_lt hL).trans hLB)

public def finalBound (C L : ℝ) : ℝ :=
  max L (max (L^3) (L * (1 + C * L)))

public lemma finalBound_ge (C : ℝ) (hL : 1 ≤ L) : 1 ≤ finalBound C L :=
  hL.trans (le_max_left _ _)

public theorem Costs.combine (h : Costs μ C L ε e G D K R d s T F W)
    (hL : 1 ≤ L) (hε : 0 < ε) (he : 0 ≤ e) :
    let B := finalBound C L
    let t := ∫[D] + ∫[K] + ∫[d]
    ∫[R] ≤ B * ∫[G] ∧
    ∫[R] ≤ B * (e / ε) * (∫[G] + ∫[K])^2 ∧
    (t ≤ ε / B → ∫[G] ≤ B * t) := by
  have hL0 := lt_of_lt_of_le zero_lt_one hL
  have hLB : L ≤ finalBound C L := le_max_left _ _
  exact ⟨(integral_scaled h.iR h.iG h.rough).trans
      (mul_le_mul_of_nonneg_right hLB (integral_nonneg h.G_nonneg)),
    transition_mass h hL0.le hε he (le_max_of_le_right (le_max_left _ _)),
    label_mass h hL0 hLB (le_max_of_le_right (le_max_right _ _))⟩

end Yamabe.Localization.Sign

end
end OAI

namespace OAI

/-!
# Integrating scene signals
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Localization.Sign.TestFields

open Manifolds Set MeasureTheory
open scoped Yamabe.NormedInstances

venues X E
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (S : TestFields X V)

@[expose] public section

def weightedExcess (r : X → ℝ) (ρ : ℝ) (x : X) :=
  r x * S.chi x ^ 8 * max 0 (S.reg x - ρ)

def weightedCutoff (r : X → ℝ) (x : X) := r x * S.orbitCutoff x ^ 4

structure LocalBounds (C ρ ε e : ℝ) (K d r : X → ℝ) : Prop where
  action (x) : S.chi x * S.kineticDensity x ≤ K x
  cutoffError (x) : τ (S.chi x) ≤ d x
  r_mem (x) : r x ∈ Icc (0:ℝ) 1
  r_measurable : Measurable r
  integrable : ∀ {f : X → ℝ}, Continuous f → Integrable f S.g.volumeMeasure
  iK : Integrable K S.g.volumeMeasure
  integratedCutoffError : Integrable d S.g.volumeMeasure
  iR : Integrable (S.weightedExcess r ρ) S.g.volumeMeasure
  hardy : SignInequality S.g S.U S.axis C ε
  sobolev : TransitionSobolev S.g r (e / ε)

end

variable {S} {C Cχ ρ L ε e : ℝ} {K d r : X → ℝ}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma integrable_W (h : S.CutoffBounds Cχ ρ L) (b : S.LocalBounds C ρ ε e K d r) :
    Integrable (S.weightedCutoff r) S.g.volumeMeasure := by
  have hs : Smooth 1 S.orbitCutoff := fun x => (h.orbitCutoffDerivative x).1
  have hi : Integrable (fun x => S.orbitCutoff x ^ 4) S.g.volumeMeasure :=
    b.integrable (hs.continuous.pow _)
  apply hi.mono
  · exact b.r_measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [weightedCutoff, norm_mul, Real.norm_of_nonneg (b.r_mem x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (b.r_mem x).2

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public lemma costs (h : S.CutoffBounds Cχ ρ L) (b : S.LocalBounds C ρ ε e K d r) :
    Costs S.g.volumeMeasure C L ε e S.regularOrbitError S.distanceError K (S.weightedExcess r ρ) d S.labelSq S.labelError S.cutoffError (S.weightedCutoff r) where
  iG := b.integrable h.guard
  iD := b.integrable h.loss
  iK := b.iK
  iR := b.iR
  integratedCutoffError := b.integratedCutoffError
  isq := b.integrable h.signTest.continuous_s
  iT := b.integrable h.continuous_T
  iF := b.integrable h.continuous_F
  iW := integrable_W h b
  G_nonneg x := mul_nonneg (h.chi_mem x).1 (sq_nonneg _)
  T_nonneg := h.T_nonneg
  F_nonneg := h.F_nonneg
  rough x := by
    rw [weightedExcess, mul_assoc]
    apply le_trans _ (h.bounds x).rough
    apply mul_le_of_le_one_left _ (b.r_mem x).2
    exact mul_nonneg (pow_nonneg (h.chi_mem x).1 _) (le_max_left _ _)
  transition x := by
    rw [weightedExcess, weightedCutoff, mul_assoc, mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (h.bounds x).transition (b.r_mem x).1
  orbitCutoff x := add_le_add le_rfl (b.action x)
  prop x := (h.bounds x).label_propagate
  label x := add_le_add (add_le_add le_rfl (b.action x)) (b.cutoffError x)
  hardy := b.hardy _ _ _ h.signTest
  sobolev :=
    b.sobolev S.orbitCutoff (fun x => L * S.cutoffError x) (fun x => (h.orbitCutoffDerivative x).1)
      (continuous_const.mul h.continuous_F)
      (fun x => ⟨(h.bounds x).orbitCutoff_sq, (h.orbitCutoffDerivative x).2⟩)

end Yamabe.Localization.Sign.TestFields

end

end OAI
