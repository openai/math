module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Radii
public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Truncation
import OAI.NumberTheory.Transcendence.Curves.Taylor.FiberMap

/-! # Local spectral estimates and height cost -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

open Curves Places Real

universe u
variable {L : Line ℚ} {A : Cover L} {Z : Type u}
variable {g : ℕ} {b c : ℝ}

def ht (x : ℂ) (v : Place) := max (v.log x) 0

lemma ht_nn (x : ℂ) (v : Place) : 0 ≤ ht x v := le_max_right _ _

lemma ht_light (x : ℂ) : Light (ht x) := (LogBoundedOn.log x).max .zero

private lemma onto (v : Place) : Function.Surjective v.hom := by
  cases v with
  | arch σ => exact σ.surjective
  | fin w => exact fun y => ⟨y,rfl⟩

private abbrev inc (v : Place) := v.hom.comp (algebraMap ℚ ℂ)

variable [Cover.SpectralKit]

private lemma db (hg : A.SplittingBudget g) (v : Place) {t : v.Ω}
    (hd : ∀ z, ‖z-t‖ < exp (-c) → L.d.eval₂ (inc v) z ≠ 0) :
    ∃ S W loss, A.DiskBounds (inc v) t (exp (-c)) S W loss ∧
      exp (-(c+2*ht ((g : ℂ)⁻¹) v)) ≤ S := by
  cases v with
  | arch σ =>
    refine ⟨_,_,_,Cover.SpectralKit.diskComplex _ _ (exp_pos _) hd,?_⟩
    rw [exp_le_exp]
    linarith [ht_nn ((g : ℂ)⁻¹) (.arch σ)]
  | fin w =>
    let v := Place.fin w
    have hp : 0 < v.abv g := v.abv.pos_iff.mpr (by exact_mod_cast hg.ne_zero)
    have t' : exp (- ht ((g : ℂ)⁻¹) v) ≤ ‖(g : v.Ω)‖ := by
      rw [← map_natCast v.hom, Place.norm_hom,
        exp_neg, inv_le_comm₀ (exp_pos _) hp, ← map_inv₀]
      exact v.le_exp_max_log _
    refine ⟨_,_,_,Cover.SpectralKit.diskFinite _ _ hg (exp_pos _) hd,?_⟩
    rw [neg_add, ← mul_neg, exp_add, two_mul, exp_add, ← sq]
    gcongr

lemma place_cauchy (hg : A.SplittingBudget g) (v : Place) {t : ℂ}
    (hd : ∀ z, v.abv (z-t) < exp (-c) → pe L z ≠ 0)
    {a : A} (hb : ∀ y : A.Pt (algebraMap ℚ ℂ), v.abv (A.z y - t) < exp (-c) →
      v.abv (y a) ≤ exp b)
    (x : A.Fiber (algebraMap ℚ ℂ) t) (n : ℕ) :
    v.abv (x.val (A.hasse n a)) ≤ exp (b + n*(c+2*ht ((g : ℂ)⁻¹) v)) := by
  have hd' : ∀ z, ‖z - v.hom t‖ < exp (-c) → L.d.eval₂ (inc v) z ≠ 0 := by
    intro z h
    obtain ⟨w,rfl⟩ := onto v z
    rw [← map_sub, Place.norm_hom] at h
    rw [inc, ← Polynomial.hom_eval₂]
    exact (map_ne_zero v.hom).mpr (hd w h)
  have hb' : ∀ y : A.Pt (inc v), ‖A.z y - v.hom t‖ < exp (-c) → ‖y a‖ ≤ exp b := by
    intro y h
    obtain ⟨w,e⟩ := onto v (A.z y)
    rw [← e, ← map_sub, Place.norm_hom] at h
    let z := (A.mapFiber v.hom (x := w) (ι := algebraMap ℚ ℂ)).symm ⟨y,e.symm⟩
    have ez : v.hom (z.val a) = y a := A.mapFiber_symm_apply ..
    rw [← ez, Place.norm_hom]
    exact hb _ (by rwa [z.property])
  obtain ⟨_,_,_,d,k⟩ := db hg v hd'
  have h := d.cauchy (exp_nonneg b) hb' (A.pushFiber v.hom x) n
  rw [Cover.coeff_taylor] at h
  change ‖v.hom (x.val (A.hasse n a))‖ * _ ≤ _ at h
  rw [Place.norm_hom] at h
  set m := c+2*ht ((g : ℂ)⁻¹) v
  apply le_of_mul_le_mul_right _ (show 0 < exp (-m) ^ n by positivity)
  rw [← exp_nat_mul, ← exp_add, show b+n*m+n*-m = b by ring, exp_nat_mul]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_nonneg _) k _) (AbsoluteValue.nonneg ..)).trans h

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
