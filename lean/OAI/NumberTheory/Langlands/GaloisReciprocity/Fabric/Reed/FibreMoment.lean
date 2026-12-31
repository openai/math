module

public import Mathlib.MeasureTheory.Measure.Regular

public import OAI.MeasureTheory.Langlands.AddsTo

/-!
# Conditional moment uniqueness on continuous fibres
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open _root_.MeasureTheory Measure

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable {μ : Measure X} [μ.InnerRegular] {q : X → Y} (hq : Continuous q)
include hq

private theorem nonpos {f : X → ℝ} (hi : Integrable f μ)
    (hf : ∀ x y, q x = q y → f x = f y)
    (h : ∀ E, MeasurableSet E → ∫ x in q ⁻¹' E, f x ∂μ = 0) :
    ∀ᵐ x ∂μ, f x ≤ 0 := by
  rw [ae_iff]
  simp only [not_le]
  by_contra hn
  obtain ⟨U,hu,hm,he⟩ :=
    (nullMeasurableSet_lt (aemeasurable_const (b := (0:ℝ))) hi.aemeasurable)
      |>.exists_measurable_subset_ae_eq
  obtain ⟨K,hk,hc,hp⟩ := hm.exists_lt_isCompact
    (show 0 < μ U by rw [measure_congr he]; exact pos_iff_ne_zero.mpr hn)
  have e := (hc.image hq).measurableSet
  have m := hq.measurable e
  have pos : ∀ x ∈ q ⁻¹' (q '' K), 0 < f x := by
    rintro x ⟨y,hy,k⟩
    rw [← hf _ _ k]
    exact hu (hk hy)
  have z := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem m).mono fun x hx => (pos x hx).le)
    hi.restrict).mp (h _ e)
  have out : ∀ᵐ x ∂μ, x ∉ K := by
    filter_upwards [(ae_restrict_iff' m).mp z] with x hx hxk
    have h' := Set.subset_preimage_image q K hxk
    exact (pos x h').ne' (hx h')
  rw [ae_iff] at out
  exact hp.ne' (by simpa using out)

theorem fibre_moment {f g : X → ℝ} (hi : Integrable f μ) (hg : Integrable g μ)
    (hf : ∀ x y, q x = q y → f x - g x = f y - g y)
    (h : ∀ E, MeasurableSet E →
      ∫ x in q ⁻¹' E, f x ∂μ = ∫ x in q ⁻¹' E, g x ∂μ) :
    f =ᵐ[μ] g := by
  have a : ∀ E, MeasurableSet E → ∫ x in q ⁻¹' E, (f-g) x ∂μ = 0 := fun E e => by
    simp only [Pi.sub_apply, integral_sub hi.restrict hg.restrict, h E e, sub_self]
  filter_upwards [nonpos hq (hi.sub hg) hf a,
    nonpos hq (hi.sub hg).neg (fun x y e => congrArg Neg.neg (hf x y e))
      (fun E e => by simp only [Pi.neg_apply,integral_neg,a E e,neg_zero])]
    with x l r
  exact sub_eq_zero.mp (l.antisymm (neg_nonpos.mp r))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
