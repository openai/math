module

public import OAI.NumberTheory.Transcendence.Groups.Arith.Levels
import OAI.NumberTheory.Transcendence.Groups.Group.Fibers
import OAI.NumberTheory.Transcendence.Groups.RSys.TranslationFibers
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Integral point bounds

Rational functions (here meaning rational *regular* functions) take
values with bounded denominators on integral points.

This holds even upstairs in an isogeny. By finite étale theory the
coordinate ring upstairs is integral over the one downstairs. Clearing
a denominator we get integrality over functions taking integer values.

And a rational subgroup with bounded denominators is virtually integral.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped nonZeroDivisors

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}

/-- On integral points, bounded denominators. -/
lemma exists_denom_of_rcoords (hg : DefinedOver ℚ (SetLike.coe G))
    (f : rcoords ℚ (SetLike.coe G)) :
    ∃ d : ℤ⁰, ∀ x ∈ subpoints G ℤ,
      (d.val : ℂ) * rpoint ℚ x f ∈ (⊥ : Subring ℂ) := by
  have h : f.val ∈ modelCoords ℚ (SetLike.coe G) :=
    hg.modelCoords_eq_rcoords.symm ▸ f.prop
  obtain ⟨d, hd⟩ := multiple_mem_adjoin_of_mem_localization_adjoin ℤ⁰ ℚ _ _ h
  refine ⟨d, fun x hx => ?_⟩
  rw [← zsmul_eq_mul]
  change (d • f.val) x ∈ _
  generalize d • f.val = b at hd ⊢
  induction hd using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact Subring.mem_bot.mpr ((mem_subpoints_int.mp hx) i)
  | algebraMap z => exact Subring.mem_bot.mpr ⟨z, rfl⟩
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

lemma exists_common_denom {I X : Type*} [Finite I] (S : Subring ℂ) (f : I → X → ℂ)
    (h : ∀ i, ∃ d : ℤ⁰, ∀ x, (d.val : ℂ) * f i x ∈ S) :
    ∃ d : ℤ⁰, ∀ i x, (d.val : ℂ) * f i x ∈ S := by
  choose d hd using h
  let := Fintype.ofFinite I
  refine ⟨∏ i, d i, fun i x => ?_⟩
  obtain ⟨m,e⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [e, mul_comm _ m, Submonoid.coe_mul, Int.cast_mul, mul_assoc]
  exact mul_mem (intCast_mem _ _) (hd i x)

open Polynomial in
lemma exists_denom_of_integral {X : Type*} {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (e : X → A →+* ℂ)
    (he : ∀ r, ∃ d : ℤ⁰, ∀ x, (d.val : ℂ) * e x (f r) ∈ (⊥ : Subring ℂ))
    (a : A) (h : f.IsIntegralElem a) :
    ∃ d : ℤ⁰, ∀ x, IsIntegral ℤ ((d.val : ℂ) * e x a) := by
  obtain ⟨p,hp,hz⟩ := h
  obtain ⟨d,hd⟩ := exists_common_denom ⊥
    (fun i : Fin p.natDegree => fun x => e x (f (p.coeff i))) (fun i => he _)
  refine ⟨d, fun x => ?_⟩
  let j := (e x).comp f
  let q := (p.scaleRoots d.val).map j
  have hq : q ∈ lifts (algebraMap ℤ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    apply Subring.mem_bot.mp
    rw [coeff_map, coeff_scaleRoots, map_mul, map_pow, map_intCast]
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · rw [show p.natDegree - i = 1 + (p.natDegree - i - 1) from by omega,
        pow_add, pow_one, ← mul_assoc, mul_comm (j _)]
      exact mul_mem (hd ⟨i,hi⟩ x) (pow_mem (intCast_mem _ _) _)
    · rw [hi, hp.coeff_natDegree, map_one, Nat.sub_self, pow_zero, one_mul]
      exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero, zero_mul]
      exact zero_mem _
  obtain ⟨p',hp',-,hm⟩ := lifts_and_natDegree_eq_and_monic hq
    (Monic.map j (by rw [monic_scaleRoots_iff]; exact hp))
  refine ⟨p', hm, ?_⟩
  rw [← eval_map, hp', eval_map, ← map_intCast j d.val]
  exact scaleRoots_eval₂_eq_zero j (by rw [← hom_eval₂, hz, map_zero])

def BoundedDenoms (Γ : Subgroup G) : Prop :=
  ∃ d : ℤ⁰, ∀ x ∈ Γ, ∀ i, IsIntegral ℤ ((d.val : ℂ) * glEntries x.val i)

lemma boundedDenoms_of_entries (Γ : Subgroup G)
    (h : ∀ i, ∃ d : ℤ⁰, ∀ x ∈ Γ, IsIntegral ℤ ((d.val : ℂ) * glEntries x.val i)) :
    BoundedDenoms Γ := by
  obtain ⟨d,hd⟩ := exists_common_denom (integralClosure ℤ ℂ).toSubring
    (fun i (x : Γ) => glEntries x.val.val i) (fun i => by
      obtain ⟨d, hd⟩ := h i
      exact ⟨d, fun x => hd x.val x.prop⟩)
  exact ⟨d, fun x hx i => hd i ⟨x,hx⟩⟩

lemma BoundedDenoms.mono {Γ Δ : Subgroup G} (h : BoundedDenoms Γ) (hle : Δ ≤ Γ) :
    BoundedDenoms Δ :=
  h.imp fun _ hd x hx => hd x (hle hx)

variable {f : G →* H}

lemma boundedDenoms_map (hg : DefinedOver ℚ (SetLike.coe G))
    (hf : Regular f) (hr : RationalOn ℚ (fun x => (f x).val)) :
    BoundedDenoms ((subpoints G ℤ).map f) := by
  apply boundedDenoms_of_entries
  intro i
  obtain ⟨d,hd⟩ := exists_denom_of_rcoords hg ⟨_,hf.subtype_val.glEntries_mem_rcoords hr i⟩
  refine ⟨d, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (bot_le (a := (integralClosure ℤ ℂ).toSubring)) (hd x hx)

lemma boundedDenoms_comap (hg : DefinedOver ℚ (SetLike.coe G))
    (hh : DefinedOver ℚ (SetLike.coe H))
    (hG : ZClosed (SetLike.coe G)) (hH : ZClosed (SetLike.coe H))
    (hf : Regular f) (hr : RationalOn ℚ (fun x => (f x).val))
    (hs : Function.Surjective f) (hk : Finite f.ker) :
    BoundedDenoms ((subpoints H ℤ).comap f) := by
  have := hG.affine_subgroup
  have := hH.affine_subgroup
  have hfin := hf.rpull_codescends hr hg hh RingHom.Finite.codescendsAlong_faithfullyFlat
    (hf.finite_etale_of_finite_ker hs hk).1
  apply boundedDenoms_of_entries
  intro i
  obtain ⟨d,hd⟩ := exists_denom_of_integral (hf.rpull hr).toRingHom
    (fun x : (subpoints H ℤ).comap f => (rpoint ℚ x.val).toRingHom)
    (fun r => by
      obtain ⟨d,hd⟩ := exists_denom_of_rcoords hh r
      refine ⟨d, fun x => ?_⟩
      change _ * (hf.rpull hr r).val x.val ∈ _
      rw [hf.rpull_val]
      exact hd (f x.val) x.prop)
    ⟨_,regular_subtype_val.glEntries_mem_rcoords rationalOn_val i⟩
    (hfin.to_isIntegral _)
  exact ⟨d, fun x hx => hd ⟨x,hx⟩⟩

lemma IsRationalPoint.int_of_integral {z : ℂ} (hr : IsRationalPoint ℚ z)
    (hz : IsIntegral ℤ z) :
    ∃ a : ℤ, (a : ℂ) = z := by
  obtain ⟨x,rfl⟩ := isRationalPoint_iff.mp hr
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp hz)
  exact ⟨a, by rw [← IsScalarTower.algebraMap_apply]; rfl⟩

lemma BoundedDenoms.vle {Γ : Subgroup G} (h : BoundedDenoms Γ) (hr : Γ ≤ subpoints G ℚ) :
    VLe Γ (subpoints G ℤ) := by
  let e (x : Γ) := x.val.val.val
  obtain ⟨⟨d,hd0⟩,hd⟩ := h
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd0
  have : NeZero (d*d).natAbs := ⟨(Int.natAbs_pos.mpr (mul_ne_zero hd0 hd0)).ne'⟩
  have hc : IsRationalPoint ℚ (d : ℂ) := isRationalPoint_iff.mpr ⟨d, map_intCast _ _⟩
  have H (x : Γ) (i j : n) : ∃ a : ℤ, (a : ℂ) = d * e x i j := by
    have hx := mem_subpoints.mp (hr x.prop)
    rw [isRationalPoint_gl_iff, isRationalPoint_matrix_iff] at hx
    exact (hc.mul (hx i j)).int_of_integral (hd x.val x.prop (false,i,j))
  choose a ha using H
  let c x i j := (a x i j : ZMod (d*d).natAbs)
  have E {x y} (he : c x = c y) (i j) :
      ∃ z : ℤ, (z : ℂ) = e (x⁻¹ * y) i j := by
    rw [← Subring.mem_bot]
    have he' : e (x⁻¹ * y) = 1 + e x⁻¹ * (e y - e x) := by
      rw [mul_sub, show e x⁻¹ * e x = 1 from x.val.val.inv_val, add_sub_cancel]
      rfl
    rw [he', Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    refine add_mem (by split <;> simp) (sum_mem fun k _ => ?_)
    obtain ⟨z,hz⟩ : d*d ∣ a y k j - a x k j := by
      simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (congrFun (congrFun he k) j)
    have hv : e y k j - e x k j = d * z := by
      apply mul_left_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast hd0)
      rw [mul_sub, ← ha, ← ha, ← mul_assoc]
      exact_mod_cast hz
    rw [Matrix.sub_apply, hv, ← mul_assoc, mul_comm _ (d : ℂ), ← ha]
    exact mul_mem (intCast_mem _ _) (intCast_mem _ _)
  refine VLe.of_finite_range c (Set.toFinite _) (fun x y he => mem_subpoints_int.mpr ?_)
  rintro ⟨(_|_),i,j⟩
  · exact E he i j
  · change ∃ z : ℤ, (z : ℂ) = e (x⁻¹ * y)⁻¹ i j
    rw [_root_.mul_inv_rev, inv_inv]
    exact E he.symm i j

lemma map_subpoints_rat (hr : RationalOn ℚ (fun x => (f x).val)) :
    (subpoints G ℚ).map f ≤ subpoints H ℚ := by
  rintro _ ⟨x,hx,rfl⟩
  exact mem_subpoints.mpr (hr.isRationalPoint (mem_subpoints.mp hx))

lemma vle_map_integral (hg : DefinedOver ℚ (SetLike.coe G))
    (hf : Regular f) (hr : RationalOn ℚ (fun x => (f x).val)) :
    VLe ((subpoints G ℤ).map f) (subpoints H ℤ) :=
  (boundedDenoms_map hg hf hr).vle
    ((Subgroup.map_mono (subpoints_int_le G)).trans (map_subpoints_rat hr))

lemma Arithmetic.vle_map {Γ : Subgroup G} (ha : Arithmetic Γ)
    (hg : DefinedOver ℚ (SetLike.coe G))
    (hf : Regular f) (hr : RationalOn ℚ (fun x => (f x).val)) :
    VLe (Γ.map f) (subpoints H ℤ) :=
  (ha.commensurable.vle.map f).trans (vle_map_integral hg hf hr)

end OAI.NumberTheory.Transcendence.Groups
