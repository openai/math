module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesSnapshot
public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic

/-!
# Tangent spectrum, read directly in a huge carrier
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open MeasureTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι]
  {C : Ac} [Abel C] [EMeasured C] {X : C} {a : Shutter X}

open Classical in
/-- Spectrum: claims about a family of cuts of a huge carrier. -/
structure Spectrum (a : Shutter X) (ι : Type) [Fintype ι] where
  μ : Measure (ι → ℝ)
  finite : IsFiniteMeasure μ
  Reads : ((ι → ℝ) → ℝ) → Sb X → Prop
  integrable {f u} : Reads f u → Integrable f μ
  plane : (ι → ℝ) → ℝ → Sb X
  mask : Set (ι → ℝ) → Sb X
  read_plane (y h) : Reads (fun x => h - y ⬝ᵥ x) (plane y h)
  read_mask {S} : MeasurableSet S → Reads (S.indicator (fun _ => 1)) (mask S)
  lower {f u t} : Reads f u → 0 ≤ t → Reads (fun x => f x - t) ((a.op t).push u)
  sup {f g u v} : Reads f u → Reads g v → Reads (f ⊔ g) (u ⊔ v)
  inf {f g u v} : Reads f u → Reads g v → Reads (f ⊓ g) (u ⊓ v)
  eGap {f g u v} : Reads f u → Reads g v →
    (elen C).eGap u v = ENNReal.ofReal (∫ x, (f x - g x) ⊔ 0 ∂μ)

attribute [instance] Spectrum.finite

namespace Spectrum

variable (S : Spectrum a ι)
  {f g : (ι → ℝ) → ℝ} {u v : Sb X}

lemma le_iff (hf : S.Reads f u) (hg : S.Reads g v) :
    u ≤ v ↔ ∀ᵐ x ∂S.μ, f x ≤ g x := by
  have kn (x) : 0 ≤ (f x - g x) ⊔ 0 := le_sup_right
  have ki : Integrable (fun x => (f x - g x) ⊔ 0) S.μ :=
    ((S.integrable hf).sub (S.integrable hg)).sup (integrable_const _)
  have e {x : ℝ} (hx : 0 ≤ x) : x ≤ 0 ↔ x = 0 := ⟨fun h => le_antisymm h hx, le_of_eq⟩
  rw [← (elen_faithful C).eGap_eq_zero, S.eGap hf hg, ENNReal.ofReal_eq_zero,
    e (integral_nonneg kn),
    integral_eq_zero_iff_of_nonneg kn ki]
  simp [Filter.EventuallyEq]

lemma eq_iff (hf : S.Reads f u) (hg : S.Reads g v) :
    u = v ↔ ∀ᵐ x ∂S.μ, f x = g x := by
  simp_rw [le_antisymm_iff, S.le_iff hf hg, S.le_iff hg hf, Filter.eventually_and]

lemma read_const (h) : S.Reads (fun _ => h) (S.plane 0 h) := by
  simpa using S.read_plane 0 h

lemma push_plane (y h) {t} (ht : 0 ≤ t) :
    (a.op t).push (S.plane y h) = S.plane y (h-t) := by
  apply (S.eq_iff (S.lower (S.read_plane _ _) ht) (S.read_plane _ _)).mpr
  exact .of_forall fun x => sub_right_comm ..

lemma mask_empty : S.mask ∅ = S.plane 0 0 := by
  simp [S.eq_iff (S.read_mask MeasurableSet.empty) (S.read_const _)]

lemma mask_univ : S.mask Set.univ = S.plane 0 1 := by
  simp [S.eq_iff (S.read_mask MeasurableSet.univ) (S.read_const _)]

variable {r t : Set (ι → ℝ)}

lemma mask_mono (hr : MeasurableSet r) (ht : MeasurableSet t) (h : r ⊆ t) :
    S.mask r ≤ S.mask t := by
  rw [S.le_iff (S.read_mask hr) (S.read_mask ht)]
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ r
  · simp [hx, h hx]
  · by_cases hxt : x ∈ t <;> simp [hx, hxt]

lemma mask_union (hr : MeasurableSet r) (ht : MeasurableSet t) :
    S.mask (r ∪ t) = S.mask r ⊔ S.mask t := by
  rw [S.eq_iff (S.read_mask (hr.union ht)) (S.sup (S.read_mask hr) (S.read_mask ht))]
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ r <;> by_cases hxt : x ∈ t <;> simp [hx, hxt]

lemma mask_inter (hr : MeasurableSet r) (ht : MeasurableSet t) :
    S.mask (r ∩ t) = S.mask r ⊓ S.mask t := by
  rw [S.eq_iff (S.read_mask (hr.inter ht)) (S.inf (S.read_mask hr) (S.read_mask ht))]
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ r <;> by_cases hxt : x ∈ t <;> simp [hx, hxt]

lemma eGap_mask (hr : MeasurableSet r) (ht : MeasurableSet t) :
    (elen C).eGap (S.mask r) (S.mask t) = S.μ (r \ t) := by
  rw [S.eGap (S.read_mask hr) (S.read_mask ht)]
  have e : (fun x => (r.indicator (fun _ => 1) x - t.indicator (fun _ => 1) x) ⊔ 0) =
      (r \ t).indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ r <;> by_cases hxt : x ∈ t <;> simp [hx, hxt]
  rw [e, integral_indicator (hr.diff ht), setIntegral_const, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

def cost (x : Sb X) (r : Set (ι → ℝ)) : ℝ :=
  ((elen C).eGap x (S.mask rᶜ)).toReal / S.μ.real r


lemma plane_le_mask_sup (hr : MeasurableSet r) (u : ι → ℝ) (h t : ℝ)
    (ok : ∀ᵐ x ∂S.μ, h - u ⬝ᵥ x ≤ 1 ∧ (x ∈ r → h - u ⬝ᵥ x ≤ t)) :
    S.plane u h ≤ S.mask rᶜ ⊔ S.plane 0 t := by
  rw [S.le_iff (S.read_plane _ _) (S.sup (S.read_mask hr.compl) (S.read_const t))]
  filter_upwards [ok] with x hx
  by_cases e : x ∈ r
  · exact le_sup_of_le_right (hx.2 e)
  · exact le_sup_of_le_left (by simpa [e] using hx.1)

lemma eGap_layer (h t : ℝ) :
    (elen C).eGap (S.plane 0 h) (S.plane 0 t) =
      ENNReal.ofReal (S.μ.real Set.univ * (h - t)) := by
  rw [S.eGap (S.read_const _) (S.read_const _), integral_const, smul_eq_mul]
  rcases le_total 0 (h-t) with e | e
  · rw [sup_eq_left.mpr e]
  · rw [sup_eq_right.mpr e, mul_zero, ENNReal.ofReal_zero]
    exact (ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg e)).symm

end Spectrum
end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
