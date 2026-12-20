module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Chorus
public import OAI.NumberTheory.RankCircuits.LT.Amp.Unimodular

/-!
# The two realizations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

open Arch Amp

namespace Knob
variable (h : Knob)

lemma star_real : star h.real = h.real := by
  rw [real,star_add, day.star_out, night.star_out]

lemma star_complex : star h.complex = h.complex := sphere.star_out _

lemma commute_complex (h' : Knob) : Commute h.complex h'.complex := sphere.commute _ _

lemma commute_cross (h' : Knob) : Commute (day.out h) (night.out h') := by
  have e : day.χ minus ≠ night.χ minus := by rw [day_χ, night_minus]; norm_num
  exact (day.orthogonal _ _ _ e).trans (night.orthogonal _ _ _ e.symm).symm

lemma commute_real (h' : Knob) : Commute h.real h'.real :=
  ((day.commute h h').add_right (h.commute_cross h')).add_left
    ((h'.commute_cross h).symm.add_right (night.commute _ _))

lemma complex_act_rotate {f : GL2 ℂ → ℂ} (hf : Continuous f)
    (g : GL2 ℂ) {k : GL2 ℂ} (hk : k ∈ orth ℂ) :
    h.complex.act f (g*k) = h.complex.act f g := by
  simpa [complex] using sphere.act_rotate h ⟨k,hk,mem_pos_complex _⟩ hf g

lemma real_eval_even {f : GL2 ℝ → ℂ} (hf : Continuous f)
    (he : ∀ g, f (g * scalar (-1)) = f g) :
    h.real f = day.out h f := by
  rw [real, Amp.add_apply, night.orthogonal_apply h (k := minus) (c := 1) hf, add_zero]
  · simpa [minus_coe]
  · rw [night_minus]; norm_num

lemma real_eval_odd {f : GL2 ℝ → ℂ} (hf : Continuous f)
    (he : ∀ g, f (g * scalar (-1)) = -f g) :
    h.real f = night.out h f := by
  rw [real, Amp.add_apply, day.orthogonal_apply h (k := minus) (c := -1) hf, zero_add]
  · simpa [minus_coe]
  · rw [day_χ]; norm_num

end Knob

namespace Arch

/-- Spherical section with zero spectral parameter. -/
def globe (g : GL2 ℂ) : ℂ := ((‖(det g : ℂ)‖ / rowSize g : ℝ) : ℂ)

lemma continuous_globe : Continuous globe :=
  Complex.continuous_ofReal.comp <| Continuous.div (by fun_prop)
    (by unfold rowSize; fun_prop) (fun g ↦ (rowSize_pos g).ne')

lemma globe_tri (z t : ℝ) (u : ℂ) {k : GL2 ℂ} (hk : k ∈ orth ℂ) :
    globe (tri z t u * k) = Real.exp (t/2) := by
  rw [globe, rowSize_mul_orth _ hk, rowSize_tri, map_mul, tri_det, Units.val_mul, norm_mul,
    orth_det hk, mul_one, norm_ray, dim_complex, ← Real.exp_sub]
  ring_nf

end Arch

lemma Knob.globe_fixed (h : Knob) : h.complex.act globe = globe :=
  funext fun _ ↦ sphere.act_fixed h continuous_globe
    (fun k _ _ _ ↦ by rw [globe_tri _ _ _ k.2.1, sphere_χ, mul_one]) (mem_pos_complex _)

end OAI.NumberTheory.RankCircuits.LT
