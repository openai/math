module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-!
# Coordinates and punctures on the affine line

In `AlgebraicGeometry.Sp`:

* `chart_polynomial`, `chart_polynomial_of_derivative`
* `snc_polynomial` for separable polynomials
-/

@[expose] public section
noncomputable section

open Polynomial

universe u

namespace RingHom

variable {R A : Type*} [CommRing R] [CommRing A]

variable {B : Type*} [CommRing B]

private lemma poly_shift {p : B →+* A} (hp : ker p ^ 2 = ⊥)
    {a b : R[X] →+* B} (h : p.comp a = p.comp b) (hc : a.comp C = b.comp C)
    (f : R[X]) :
    b f = a f + a (derivative f) * (b X - a X) := by
  have hm : b X - a X ∈ ker p :=
    mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun h.symm _)
  have h2 : (b X - a X)^2 = 0 := by simpa [hp] using Ideal.pow_mem_pow hm 2
  have hev (c : R[X] →+* B) (g : R[X]) : (g.map (c.comp C)).eval (c X) = c g := by
    rw [← eval₂_eq_eval_map, ← coe_eval₂RingHom]
    have : eval₂RingHom (c.comp C) (c X) = c := by ext <;> simp
    rw [this]
  have he := eval_add_of_sq_eq_zero (f.map (a.comp C)) (a X) _ h2
  rw [add_sub_cancel, hev, derivative_map, hev, hc, hev] at he
  exact he

lemma FormallyEtale.formalChart_polynomial {a : R[X] →+* A} (ha : a.FormallyEtale)
    (f : R[X]) (hu : IsUnit (a (derivative f))) :
    (a.comp C).FormalChart (fun _ : Unit => a f) := by
  rw [formalChart_iff]
  constructor
  · refine .of_lift ?_
    intro D _ p surj hp r hr v hv
    -- First lift without the value constraint.
    obtain ⟨x, hx⟩ := surj (a X)
    have lift (y : D) (hy : p y = a X) :
        ∃ b : A →+* D, p.comp b = RingHom.id A ∧ b.comp (a.comp C) = r ∧ b (a X) = y := by
      have h : p.comp (eval₂RingHom r y) = a := by
        ext t
        · simp only [coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
          exact DFunLike.congr_fun hr t
        · simpa using hy
      obtain ⟨b, hb, hbo⟩ := ha.formallySmooth.lift (a := RingHom.id A) surj ⟨2, hp⟩
        (r := eval₂RingHom r y) (by simpa using h)
      refine ⟨b, hb, ?_, ?_⟩
      · rw [← comp_assoc, hbo]; ext; simp
      · simpa using DFunLike.congr_fun hbo X
    obtain ⟨b, hb, hbr, hbx⟩ := lift x hx
    -- Correct by Newton.
    obtain ⟨u, hu⟩ := (hu.map b).exists_right_inv
    have he : p (b (a f)) = a f := DFunLike.congr_fun hb _
    obtain ⟨c, hc, hcr, hcx⟩ := lift (x + u * (v () - b (a f)))
      (by simp only [map_add, hx, map_mul, map_sub, hv, he, sub_self, mul_zero, add_zero])
    refine ⟨c, hc, hcr, fun _ => ?_⟩
    have h := poly_shift hp (a := b.comp a) (b := c.comp a)
      (by simp only [← comp_assoc, hb, hc]) (by simp only [comp_assoc, hbr, hcr]) f
    simp only [coe_comp, Function.comp_apply] at h
    rw [h, hbx, hcx, add_sub_cancel_left, ← mul_assoc, hu, one_mul, add_sub_cancel]
  · refine .of_ext ?_
    intro D _ p hp b c hb hc hbc he
    refine ha.formallyUnramified.ext ⟨2, hp⟩ (hb.trans hc.symm) ?_
    have hcc : (b.comp a).comp C = (c.comp a).comp C := by simpa [comp_assoc] using hbc
    ext t
    · exact DFunLike.congr_fun hcc t
    · have h := poly_shift hp (by simp only [← comp_assoc, hb, hc]) hcc f
      simp only [coe_comp, Function.comp_apply] at h
      rw [he ()] at h
      have hz := add_left_cancel (h.symm.trans (add_zero _).symm)
      exact (sub_eq_zero.mp ((hu.map b).mul_right_eq_zero.mp hz)).symm

end RingHom

open CategoryTheory

namespace AlgebraicGeometry.Sp

variable {R : Type u} [CommRing R]

lemma chart_polynomial_of_derivative (f : R[X]) (x : Sp R[X])
    (hd : derivative f ∉ x.asIdeal) :
    (map C).Chart x (fun _ : Unit => raw f x) := by
  have : LocallyOfFinitePresentation (map (algebraMap R R[X])) :=
    (fp_map_iff _).mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  refine chart_iff.mpr ⟨Scheme.Hom.fpAt (map (algebraMap R R[X])) x, ?_⟩
  rw [map_pt, toRingHom_pt]
  refine (formallyEtale_ptOs x).formalChart_polynomial f ?_
  rw [← Scheme.pt.support_ptOs x, ← pt_toRingHom ((Sp _).ptOs x)] at hd
  exact IsLocalRing.notMem_maximalIdeal.mp hd

lemma chart_polynomial (x : Sp R[X]) :
    (map C).Chart x (fun _ : Unit => raw X x) :=
  chart_polynomial_of_derivative X x (by simpa [Ideal.eq_top_iff_one] using x.isPrime.ne_top)

open Scheme.Hom

lemma snc_polynomial (f : R[X]) (sep : f.Separable) :
    (map C).SNC (fun _ : Unit => ideal (Ideal.span {f})) := by
  refine snc_iff.mpr fun x => ?_
  by_cases hf : f ∈ x.asIdeal
  · have hd : derivative f ∉ x.asIdeal := by
      obtain ⟨a, b, h⟩ := sep
      intro hd
      apply x.isPrime.ne_top
      rw [Ideal.eq_top_iff_one, ← h]
      exact add_mem (Ideal.mul_mem_left _ _ hf) (Ideal.mul_mem_left _ _ hd)
    refine SNCAt.of_raw (fun _ : Unit => raw f) (chart_polynomial_of_derivative f x hd).coord
      (fun _ => regAt_raw ..) Subtype.val_injective (fun _ => Filter.Eventually.of_forall fun y => ?_)
    rw [stalk_ideal, Ideal.map_span, Set.image_singleton, raw_apply]
  · refine SNCAt.of_inactive (fun _ => ?_) (chart_polynomial x).smoothAt
    rwa [mem_support_ideal, Ideal.span_singleton_le_iff_mem]

end AlgebraicGeometry.Sp
