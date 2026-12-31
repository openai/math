module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Forcing equality on each slice from twisted moment identities

The function `f` will be given by the local class maps, `g` by the
candidate character. The hypothesis `hd` is agreement of `f` whenever
Galois images are conjugate. Hence `f` factors through a continuous
class function (extend from the saturation of the supports). Choosing the
conjugate function in the identity forces `f = g` by strict convexity.
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open Set MeasureTheory
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G]
variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

private lemma central_extension {s : Finset ι} {K : ∀ i, Set (X i)}
    {P : ∀ i, X i → G} {f : ∀ i, X i → ℂ}
    (hp : ∀ i ∈ s, Continuous (P i)) (hf : ∀ i ∈ s, Continuous (f i))
    (hc : ∀ i ∈ s, IsCompact (K i))
    (hd : ∀ i ∈ s, ∀ x ∈ K i, ∀ j ∈ s, ∀ y ∈ K j,
      IsConj (P i x) (P j y) → f i x = f j y) :
    ∃ h : C(G,ℂ), (∀ a b, h (a*b*a⁻¹) = h b) ∧
      ∀ i ∈ s, ∀ x ∈ K i, h (P i x) = f i x := by
  let : TopologicalSpace (ConjAct G) := inferInstanceAs (TopologicalSpace G)
  have : ProperSMul (ConjAct G) G :=
    ⟨(show Continuous (fun x : G × G => (x.1 * x.2 * x.1⁻¹,x.2)) by fun_prop).isProperMap⟩
  let Q := Quotient (MulAction.orbitRel (ConjAct G) G)
  let p : G → Q := Quotient.mk _
  have cp : Continuous p := continuous_quotient_mk'
  let L := ⋃ i ∈ s, (fun x => (p (P i x), f i x)) '' K i
  have : CompactSpace L := isCompact_iff_compactSpace.mp
    (s.finite_toSet.isCompact_biUnion fun i hi =>
      (hc i hi).image ((cp.comp (hp i hi)).prodMk (hf i hi)))
  let e (x : L) := x.val.1
  have he : Topology.IsClosedEmbedding e := by
    apply (show Continuous e by fun_prop).isClosedEmbedding
    rintro ⟨u,hu⟩ ⟨v,hv⟩ eq
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_iUnion₂.mp hu
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_iUnion₂.mp hv
    refine Subtype.ext (Prod.ext eq (hd i hi x hx j hj y hy ?_))
    change p (P i x) = p (P j y) at eq
    obtain ⟨a,ha⟩ := MulAction.orbitRel_apply.mp (Quotient.exact eq.symm)
    exact isConj_iff.mpr ⟨a.ofConjAct,ha⟩
  obtain ⟨h,hh⟩ := ContinuousMap.exists_extension he
    (⟨fun x => x.val.2, by fun_prop⟩ : C(L,ℂ))
  refine ⟨⟨_,h.continuous.comp cp⟩, fun a b => congrArg h
    (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨ConjAct.toConjAct a,rfl⟩)),
      fun i hi x hx => ?_⟩
  exact DFunLike.congr_fun hh ⟨_, mem_iUnion₂.mpr ⟨i,hi,x,hx,rfl⟩⟩

variable [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]

private lemma pol {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (conj x * x - conj x * y).re = Complex.normSq (x-y) / 2 := by
  replace hx := show Complex.normSq x = 1 by rw [Complex.normSq_eq_norm_sq,hx]; norm_num
  replace hy := show Complex.normSq y = 1 by rw [Complex.normSq_eq_norm_sq,hy]; norm_num
  simp [Complex.normSq_apply] at *
  linear_combination (hx - hy)/2

theorem force_local {s : Finset ι} {K : ∀ i, Set (X i)} {w : ι → ℝ}
    {P : ∀ i, X i → G} {f g : ∀ i, X i → ℂ} {μ : ∀ i, Measure (X i)}
    (hm : ∀ i ∈ s, IsFiniteMeasure (μ i)) (hw : ∀ i ∈ s, 0 < w i)
    (hp : ∀ i ∈ s, Continuous (P i)) (hf : ∀ i ∈ s, Continuous (f i))
    (hg : ∀ i ∈ s, Continuous (g i))
    (hc : ∀ i ∈ s, IsCompact (K i)) (hk : ∀ i ∈ s, K i ∈ ae (μ i))
    (nf : ∀ i ∈ s, ∀ x, ‖f i x‖ = 1) (ng : ∀ i ∈ s, ∀ x, ‖g i x‖ = 1)
    (hd : ∀ i ∈ s, ∀ x ∈ K i, ∀ j ∈ s, ∀ y ∈ K j,
      IsConj (P i x) (P j y) → f i x = f j y)
    (mom : ∀ h : C(G,ℂ), (∀ a b, h (a*b*a⁻¹) = h b) →
      ∑ i ∈ s, (w i : ℂ) * ∫ x, h (P i x) * f i x ∂μ i =
      ∑ i ∈ s, (w i : ℂ) * ∫ x, h (P i x) * g i x ∂μ i) :
    ∀ i ∈ s, ∀ x ∈ (μ i).support, f i x = g i x := by
  obtain ⟨h,cen,eq⟩ := central_extension hp
    (f := fun i x => conj (f i x)) (fun i hi => (hf i hi).star) hc
    (fun i hi x hx j hj y hy h => congrArg _ (hd i hi x hx j hj y hy h))
  let D i x := h (P i x) * f i x - h (P i x) * g i x
  have int i (hi : i ∈ s) (u : X i → ℂ) (hu : Continuous u) (nu : ∀ x, ‖u x‖ = 1) :
      Integrable (fun x => h (P i x) * u x) (μ i) := by
    have := hm i hi
    exact Integrable.of_bound ((h.continuous.comp (hp i hi)).mul hu).aestronglyMeasurable ‖h‖
      (ae_of_all _ fun x => by rw [norm_mul,nu,mul_one]; exact h.norm_coe_le_norm _)
  have A i hi := int i hi _ (hf i hi) (nf i hi)
  have B i hi := int i hi _ (hg i hi) (ng i hi)
  have int i (hi : i ∈ s) : Integrable (D i) (μ i) := (A i hi).sub (B i hi)
  have zero : ∑ i ∈ s, (w i : ℂ) * ∫ x, D i x ∂μ i = 0 := by
    have e := sub_eq_zero.mpr (mom h cen)
    rw [← Finset.sum_sub_distrib] at e
    refine Eq.trans (Finset.sum_congr rfl (fun i hi => ?_)) e
    unfold D
    rw [integral_sub (A i hi) (B i hi), mul_sub]
  have real : ∑ i ∈ s, w i * ∫ x, (D i x).re ∂μ i = 0 := by
    replace zero := congrArg Complex.re zero
    rw [Complex.re_sum, Complex.zero_re] at zero
    refine Eq.trans (Finset.sum_congr rfl (fun i hi => ?_)) zero
    simpa using congrArg (w i * ·) (integral_re (int i hi))
  have dz i (hi : i ∈ s) x (hx : x ∈ K i) :
      (D i x).re = Complex.normSq (f i x - g i x) / 2 := by
    unfold D
    rw [eq i hi x hx, pol (nf i hi x) (ng i hi x)]
  have pos i (hi : i ∈ s) : ∀ᵐ x ∂μ i, 0 ≤ (D i x).re := by
    filter_upwards [hk i hi] with x hx
    rw [dz i hi x hx]; exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (hw i hi).le (integral_nonneg_of_ae (pos i hi)))] at real
  intro i hi
  have null := (integral_eq_zero_iff_of_nonneg_ae (pos i hi) (int i hi).re).mp
    ((mul_eq_zero.mp (real i hi)).resolve_left (hw i hi).ne')
  have agrees : ∀ᵐ x ∂μ i, f i x = g i x := by
    filter_upwards [null,hk i hi] with x hx hx'
    rw [dz i hi x hx'] at hx
    simpa [sub_eq_zero] using hx
  exact fun x hx => Measure.support_subset_of_isClosed (isClosed_eq (hf i hi) (hg i hi))
    agrees hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
