module

public import OAI.NumberTheory.Langlands.SU2.Lie
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import OAI.NumberTheory.Langlands.LieCompact
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-!
# Integrating Lie algebra maps out of su₂

Elementary proof by factoring unit quaternions into pairs of half-turn lifts.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace SU2
open LieAlg
open scoped Quaternion
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Real

private theorem common_pure (x y : ℍ) :
    ∃ a : SU2, a.re = 0 ∧ (x * a).re = 0 ∧ (y * a).re = 0 := by
  let r (x : ℍ) := realPart.comp (LinearMap.mulLeft ℝ x)
  let L := realPart.prod ((r x).prod (r y))
  obtain ⟨q,hq,hne⟩ : ∃ q : ℍ, L q = 0 ∧ q ≠ 0 := by
    by_contra! h
    have hi : Function.Injective L :=
      fun x y e => sub_eq_zero.mp (h _ (by rw [map_sub, e, sub_self]))
    have := LinearMap.finrank_le_finrank_of_injective hi
    simp [Quaternion.finrank_eq_four] at this
  let a : SU2 := ⟨‖q‖⁻¹ • q, by simp [norm_smul, hne]⟩
  have h : L a = 0 := by
    change L (_ • q) = 0
    rw [map_smul, hq, smul_zero]
  exact ⟨a, congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h, congrArg (Prod.snd ∘ Prod.snd) h⟩

private theorem cross_turn (x : LieAlg SU2) (a : SU2) (ha : a.re = 0)
    (h : (vec x * a).re = 0) : Ad a x = -x := by
  have s {q : ℍ} (h : q.re = 0) : star q = -q := by
    have := q.self_add_star'
    rw [h, mul_zero, Quaternion.coe_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  have e := s h
  rw [star_mul, s ha, s (re_vec _), neg_mul_neg] at e
  apply vec_injective
  rw [vec_Ad, e, neg_mul, mul_assoc, ← coe_mul, mul_inv_cancel, coe_one, mul_one, map_neg]

private theorem cross_log (g a : SU2) (ha : a.re = 0) (h : (g * a).re = 0) :
    ∃ x : LieAlg SU2, exp x = g ∧ Ad a x = -x := by
  obtain ⟨x,hx⟩ := exp_surjective g
  let r := Real.cos ‖vec x‖
  let s := Real.sin ‖vec x‖ / ‖vec x‖
  have eq : (g : ℍ) = r + s • vec x := by
    rw [← hx, coe_exp, Quaternion.exp_of_re_eq_zero _ (re_vec _)]
  have ha' : (a : ℍ).re = 0 := ha
  unfold re at h
  rw [coe_mul, eq, add_mul, smul_mul_assoc, Quaternion.re_add, Quaternion.re_smul] at h
  simp [ha'] at h
  rcases h with hs|h
  · rw [hs, zero_smul, add_zero] at eq
    have hinv : g⁻¹ = g := ext (by rw [coe_inv_eq_star, eq]; simp)
    rcases self_inverse hinv with hg|hg
    · exact ⟨0, by simp [hg]⟩
    obtain ⟨b,hb,hb',_⟩ := common_pure a 0
    refine ⟨π • axis b, ext ?_, ?_⟩
    · rw [coe_exp_axis hb, hg]; simp
    have hb'' : (vec (axis b) * a).re = 0 := by
      rw [vec_axis hb]
      exact (re_mul_comm b a).trans hb'
    rw [map_smul, cross_turn _ _ ha hb'', smul_neg]
  · exact ⟨_,hx,cross_turn x a ha (by simpa [ha'])⟩

variable {H : Type*} [Group H] [TopologicalSpace H] [IsMatrixLie H]

private theorem deriv_ad (x y : LieAlg H) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Ad (exp (u • x)) y) ⁅x, Ad (exp (t • x)) y⁆ t := by
  have h := hasDerivAt_Ad_exp x (Ad (exp (t • x)) y)
  rw [← sub_self t] at h
  have h' := h.comp_sub_const t t
  simpa only [Function.comp_def, ← Ad_mul, ← exp_add_smul, sub_add_cancel] using h'

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  (f : LieAlg SU2 →ₗ⁅ℝ⁆ LieAlg G)

open scoped RealInnerProductSpace

private theorem intertwine (x y : LieAlg SU2) :
    Ad (exp (f x)) (f y) = f (Ad (exp x) y) := by
  let z (t : ℝ) := Ad (exp (t • f x)) (f y) - f (Ad (exp (t • x)) y)
  have h (t : ℝ) : HasDerivAt (fun u => ⟪z u, z u⟫) 0 t := by
    have hmap := f.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (deriv_ad x y t)
    have hz : HasDerivAt z ⁅f x, z t⁆ t := by
      unfold z
      rw [lie_sub, ← f.map_lie]
      exact (deriv_ad _ _ _).sub hmap
    simpa only [real_inner_comm ⁅f x, z t⁆ (z t), inner_lie, lie_self, inner_zero_right, add_zero] using
      (hz.inner (𝕜 := ℝ) hz)
  have he := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0
  simpa [z, sub_eq_zero] using he

private theorem prod_half (x : LieAlg H) (a : H) (h : Ad a x = -x) :
    exp x * a = exp ((1/2 : ℝ) • x) * a * (exp ((1/2 : ℝ) • x))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, mul_assoc]
  have e : a * exp ((1/2 : ℝ) • x) = _ :=
    eq_mul_of_mul_inv_eq (exp_Ad a ((1/2 : ℝ) • x)).symm
  rw [e, ← mul_assoc, map_smul, h, smul_neg, ← neg_smul]
  rw [show exp x * exp ((-(1/2 : ℝ)) • x) = exp ((1/2 : ℝ) • x) by
    nth_rw 1 [← one_smul ℝ x]; rw [← exp_add_smul]; norm_num]

private def pureVal (a : SU2) := exp (f ((π/2) • axis a))

-- On pure elements conjugation by exponentials is already implemented by pureVal.
-- If a flips x, the action by the half exponential gives the full exponential
-- by multiplying through.
private theorem pair (x : LieAlg SU2) (a : SU2) (ha : a.re = 0) (h : Ad a x = -x) :
    pureVal f (exp x * a) = exp (f x) * pureVal f a := by
  have ha' : exp ((π/2) • axis a) = a := ext (by rw [coe_exp_axis ha]; simp)
  have flip : Ad (pureVal f a) (f x) = -(f x) := by
    rw [pureVal, intertwine, ha', h, map_neg]
  rw [prod_half x a h, prod_half (f x) _ flip]
  unfold pureVal
  rw [axis_conj ha, ← map_smul (Ad _), ← intertwine, exp_Ad, map_smul f]

private theorem reduced {x y : LieAlg SU2} (h : exp x = exp y) : exp (f x) = exp (f y) := by
  obtain ⟨a,ha,hx,hy⟩ := common_pure (vec x) (vec y)
  apply mul_right_cancel (b := pureVal f a)
  rw [← pair _ _ _ ha (cross_turn _ _ ha hx), ← pair _ _ _ ha (cross_turn _ _ ha hy), h]

open Filter Topology

theorem exists_integral : ∃ g : SU2 →ₜ* G, LieAlg.map g = f := by
  let p (a : SU2) := exp (f ((exp_surjective a).choose))
  have hp x : p (exp x) = exp (f x) := reduced f (exp_surjective _).choose_spec
  have hpure (g a : SU2) (ha : a.re = 0) (h : (g * a).re = 0) :
      p g * pureVal f a = pureVal f (g * a) := by
    obtain ⟨x,rfl,hx⟩ := cross_log g a ha h
    rw [hp, pair _ _ _ ha hx]
  have hp1 : p 1 = 1 := by simpa using hp 0
  have hpm (g k : SU2) : p (g * k) = p g * p k := by
    obtain ⟨a,ha,h,h'⟩ := common_pure k ↑(g * k : SU2)
    change ((g * k) * a).re = 0 at h'
    apply mul_right_cancel (b := pureVal f a)
    rw [hpure _ _ ha h', mul_assoc, mul_assoc, hpure k a ha h, hpure g (k * a) h (by rwa [← mul_assoc])]
  let q : SU2 →* G := ⟨⟨p, hp1⟩, hpm⟩
  have hc : Continuous q := by
    apply continuous_of_continuousAt_one q
    change Tendsto p (𝓝 1) (𝓝 (p 1))
    rw [hp1, ← map_nhds_exp, tendsto_map'_iff]
    simpa [ContinuousAt, Function.comp_def, hp] using
      (continuous_exp.comp f.toLinearMap.continuous_of_finiteDimensional).continuousAt (x := 0)
  refine ⟨⟨q,hc⟩, ?_⟩
  ext x
  apply eq_of_exp_smul
  intro t
  rw [← map_smul, exp_map, ← map_smul]
  exact hp _

end OAI.NumberTheory.Langlands.SU2
