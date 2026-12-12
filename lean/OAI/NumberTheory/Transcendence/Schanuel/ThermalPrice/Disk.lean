module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Bounds
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Thermal maximum principle. For a holomorphic family continuous up to
the frontier, each tensor power value lies in the closed convex hull
of its frontier values by scalar maximum principle. The dimension
is at most polynomial; pay ordinary sum overhead on convex
combinations shortened by Carathéodory. Pass to the rate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

namespace Thermal

open Bornology

private lemma hull {J : Type} [Fintype J] {S : Set ℂ} (hS : IsBounded S)
    {f : ℂ → J → ℂ} (hf : DiffContOnCl ℂ f S)
    {z} (hz : z ∈ closure S) :
    f z ∈ closure (convexHull ℝ (f '' frontier S)) := by
  by_contra! h
  obtain ⟨ℓ,b,hb,hz'⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (convex_convexHull ℝ _).closure isClosed_closure h
  have g : DiffContOnCl ℂ (fun w => Complex.exp (ℓ (f w))) S := by
    refine ⟨(ℓ.differentiable.comp_differentiableOn hf.1).cexp,
      (ℓ.continuous.comp_continuousOn hf.2).cexp⟩
  apply not_le_of_gt hz'
  change (ℓ (f z)).re ≤ b
  rw [← Real.exp_le_exp, ← Complex.norm_exp]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hS g ?_ hz
  intro w hw
  rw [Complex.norm_exp, Real.exp_le_exp]
  exact le_of_lt (hb (f w) (subset_closure (subset_convexHull _ _ ⟨w, hw, rfl⟩)))

variable {X : Type} [Fintype X] [Nonempty X]
variable {t : ℝ} (P : Thermal t)

private lemma hull_le {J : Type} [Fintype J] (m : X → J) (hm : 2 ≤ Fintype.card J)
    {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {U : Set (J → ℂ)} {b} (hb : 0 ≤ b) (h : ∀ y ∈ U, P.ρ L (y ∘ m) ≤ b)
    {x} (hx : x ∈ closure (convexHull ℝ U)) :
    P.ρ L (x ∘ m) ≤ b * 2 ^ ((width s + t) * 3 * bits J) := by
  have hw := add_nonneg (PeriodRelations.TensorCost.width_nonneg s) P.tpos.le
  refine closure_minimal ?_ (isClosed_le
      ((P.continuous L).comp (show Continuous (fun x : J → ℂ => x ∘ m) by
        unfold Function.comp; fun_prop)) continuous_const) hx
  clear hx x
  intro x hx
  change P.ρ L (x ∘ m) ≤ _
  obtain ⟨I,_,z,w,hz,hi,hw',h1,rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hi' := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  simp [Module.finrank_pi_fintype] at hi'
  rw [show (∑ i, w i • z i) ∘ m = ∑ i, (w i : ℂ) • (z i ∘ m) by ext; simp,
    mul_comm b]
  refine (P.sum_le hs hL (b := b) ?_).trans (mul_le_mul_of_nonneg_right ?_ hb)
  · intro i
    have hw1 : w i ≤ 1 := h1 ▸ Finset.single_le_sum (fun i _ => (hw' i).le) (Finset.mem_univ i)
    rw [P.smul, Complex.norm_real, Real.norm_of_nonneg (hw' i).le]
    exact (mul_le_of_le_one_left (P.nonneg ..)
      (Real.rpow_le_one (hw' i).le hw1 P.tpos.le)).trans (h _ (hz ⟨i,rfl⟩))
  · have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    rw [show (width s + t) * 3 * bits J = bits J * (↑(3:ℕ)) * (width s + t) by push_cast; ring,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), rpow_bits]
    refine Real.rpow_le_rpow (by positivity) ?_ hw
    exact_mod_cast (show Fintype.card I ≤ Fintype.card J ^ 3 by
      nlinarith [Nat.mul_le_mul_left (Fintype.card J ^ 2) hm])

/-- Maximum principle for thermal price. -/
theorem le_of_frontier (L : Layout Plane X)
    {S : Set ℂ} (hS : IsBounded S) {f : ℂ → X → ℂ} (hf : DiffContOnCl ℂ f S)
    {b} (h : ∀ z ∈ frontier S, P.ρ L (f z) ≤ b)
    {z} (hz : z ∈ closure S) :
    P.ρ L (f z) ≤ b := by
  obtain ⟨w,hw,_⟩ := Complex.exists_mem_frontier_isMaxOn_norm hS
    (closure_nonempty_iff.mp ⟨z,hz⟩) hf
  have hb := (P.nonneg ..).trans (h w hw)
  let s := insert 0 L.finite_supp.toFinset
  have hc := add_nonneg (PeriodRelations.TensorCost.width_nonneg s) P.tpos.le
  refine Profile.le_of_slow X hb (show 0 ≤ (width s + t) * 3 by positivity) fun n => ?_
  by_cases h0 : n = 0
  · subst n
    simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2)
      (mul_nonneg (mul_nonneg hc (by norm_num : (0:ℝ) ≤ 3)) (bits_nonneg (X → Fin 1)))
  let g (w : ℂ) (a : X → Fin (n+1)) := ∏ i, f w i ^ (a i).val
  have hg : DiffContOnCl ℂ g S := by
    have := hf.1; have := hf.2; unfold g
    constructor <;> fun_prop
  have eq (w) : g w ∘ (@wordType X n) = tpow (f w) n := by
    ext x
    simp only [Function.comp_apply, g, tpow, tpi]
    rw [← Fintype.prod_fiberwise x (fun i => f w (x i))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [show ∀ i : {i // x i = j}, x i.val = j from fun i => i.property,
      wordType, Nat.card_eq_fintype_card]
  rw [← P.pow, ← eq]
  refine P.hull_le _ ?_ (by simp [s]) ((L.supp_pow n).trans (by simp [s]))
    (pow_nonneg hb n) ?_ (hull hS hg hz)
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact (show 2 ≤ n+1 by omega).trans (Nat.le_self_pow Fintype.card_pos.ne' _)
  · rintro _ ⟨w,hw,rfl⟩
    rw [eq, P.pow]
    exact pow_le_pow_left₀ (P.nonneg ..) (h w hw) n

theorem disk (L : Layout Plane X) {c : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → X → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball c r))
    {b} (h : ∀ z ∈ Metric.sphere c r, P.ρ L (f z) ≤ b)
    {z} (hz : z ∈ Metric.closedBall c r) :
    P.ρ L (f z) ≤ b :=
  P.le_of_frontier L Metric.isBounded_ball hf (by rwa [frontier_ball _ hr.ne'])
    (by rwa [closure_ball _ hr.ne'])

end Thermal

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
