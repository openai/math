module

public import OAI.NumberTheory.ShaFiniteness.Pad.Fiber

/-!
# Relative uniformizer polynomial and contact formula

With a uniformizer x upstairs (L), let r(X) be its orbit polynomial
relative to the local field downstairs (K).

* All coefficients are integral.
* Its constant term is itself a uniformizer downstairs.
* At x, the value of any other inertia conjugate r' of r is dominated
  by r'(0) - r(0). Taking logs gives the fiber formula for contacts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K L : Amb} {e : Pad p} (h : stab L e ≤ stab K e)

open scoped Classical

open Polynomial
variable [NumberField L] {x : ℂ}

def relpoly (h : stab L e ≤ stab K e) (x : ℂ) (a : Orbit K e) : ℂ[X] :=
  ∏ b ∈ fiber h a, (X - C (rep b x))


lemma relpoly_monic (x : ℂ) (a : Orbit K e) : (relpoly h x a).Monic :=
  monic_prod_X_sub_C _ _

lemma eval_relpoly (x : ℂ) (a : Orbit K e) (y : ℂ) :
    (relpoly h x a).eval y = ∏ b ∈ fiber h a, (y - rep b x) := by
  simp [relpoly, eval_prod]

lemma relpoly_coeff_move (hx : x ∈ loc L e) (g : inertia e) (i : ℕ) :
    g.val ((relpoly h x 1).coeff i) = (relpoly h x (mk K g)).coeff i := by
  have hm : (relpoly h x 1).map g.val.toRingHom = relpoly h x (mk K g) := by
    unfold relpoly
    rw [Polynomial.map_prod, ← smul_base]
    refine Finset.prod_bijective _ (MulAction.bijective g) (fun b => fiber_smul h _ b 1)
      (fun b _ => ?_)
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, rep_smul _ _ hx]
    rfl
  rw [← hm, coeff_map]
  rfl

lemma relpoly_coeff_mem (hx : x ∈ loc L e) (i : ℕ) :
    (relpoly h x 1).coeff i ∈ loc K e :=
  mem_loc.mpr fun g hg => by rw [relpoly_coeff_move h hx, mk_eq_one.mpr hg]


lemma relpoly_integral (hx : Uniform L e x) (i : ℕ) :
    ‖e ((relpoly h x 1).coeff i)‖ ≤ 1 := by
  let f := e.symm.toRingHom.comp (algebraMap (cpInt p) (Cp p))
  have he (y : ℂ) : y ∈ Set.range f ↔ ‖e y‖ ≤ 1 := by
    refine ⟨?_, fun hy => ⟨⟨e y,hy⟩,e.symm_apply_apply y⟩⟩
    rintro ⟨z,rfl⟩
    change ‖e (e.symm _)‖ ≤ 1
    rw [e.apply_symm_apply]
    exact z.property
  have hr : relpoly h x 1 ∈ liftsRing f := by
    refine prod_mem fun b _ => (liftsRing f).sub_mem (X_mem_lifts f) (C'_mem_lifts ((he _).mpr ?_))
    rw [rep_norm b hx.mem, hx.norm]
    exact rad_lt.le
  exact (he _).mp ((lifts_iff_coeff_lifts _).mp hr i)

variable [NumberField K]

lemma relpoly_natDegree (x : ℂ) (a : Orbit K e) : (relpoly h x a).natDegree = rel L K e :=
  (natDegree_finsetProd_X_sub_C_eq_card ..).trans (card_fiber h a)

lemma relpoly_uniform (hx : Uniform L e x) :
    Uniform K e ((relpoly h x 1).coeff 0) := by
  refine ⟨relpoly_coeff_mem h hx.mem _, ?_⟩
  rw [coeff_zero_eq_eval_zero, eval_relpoly, map_prod, norm_prod, ← rad_rel h, ← card_fiber h 1,
    ← Finset.prod_const]
  exact Finset.prod_congr rfl (fun b _ => by rw [zero_sub, map_neg, norm_neg, rep_norm b hx.mem,
    hx.norm])


lemma eval_relpoly_norm (hx : Uniform L e x) {a : Orbit K e} (ha : a ≠ 1) :
    ‖e ((relpoly h x a).eval x)‖ = sep (padRes K e) (emb a) := by
  have u := relpoly_uniform h hx
  have sep := u.sep a 1
  rw [Ram.sep_symm, emb_one, rep_one u.mem] at sep
  rw [sep]
  have hz : (relpoly h x 1).eval x = 0 := by
    rw [eval_relpoly]
    exact Finset.prod_eq_zero ((mem_fiber h).mpr (restrict_one h))
      (by rw [rep_one hx.mem, sub_self])
  let R := relpoly h x a - relpoly h x 1
  let f i := e (R.coeff i * x ^ i)
  have hf i :
      ‖f i‖ =
        ‖e (rep a ((relpoly h x 1).coeff i)) - e ((relpoly h x 1).coeff i)‖ * rad L e ^ i := by
    have hh := relpoly_coeff_move h hx.mem a.out i
    rw [mk_out] at hh
    dsimp only [f,R]
    rw [coeff_sub, map_mul, map_pow, ← hh, map_sub, norm_mul, norm_pow, hx.norm]
    rfl
  have h0 := hf 0
  rw [pow_zero, mul_one] at h0
  have hp : 0 < ‖f 0‖ := by
    rw [h0, norm_sub_rev]
    exact u.sep_pos ha
  have hm : (relpoly h x a).eval x = R.eval x := by rw [eval_sub, hz, sub_zero]
  rw [hm, eval_eq_sum_range, map_sum, ← h0]
  refine cp_sum_dominant (f := f) (Finset.mem_range.mpr (Nat.succ_pos _)) hp (fun i _ hi => ?_)
  rw [hf]
  apply lt_of_le_of_lt _ (mul_lt_of_lt_one_right hp (pow_lt_one₀ (rad_pos (K := L) (e := e)).le rad_lt hi))
  apply mul_le_mul_of_nonneg_right _ (pow_pos rad_pos i).le
  rw [h0]
  have hs := u.distance_le (relpoly_coeff_mem h hx.mem i) (relpoly_integral h hx i) a 1
  rwa [rep_one u.mem, rep_one (relpoly_coeff_mem h hx.mem i)] at hs

open Real

lemma sum_cost_fiber {a : Orbit K e} (ha : a ≠ 1) :
    ∑ b ∈ fiber h a, cost b = cost a := by
  obtain ⟨x,hx⟩ := exists_uniform L e
  rw [show cost a = -log (sep (padRes K e) (emb a)) from rfl, ← eval_relpoly_norm h hx ha,
    eval_relpoly, map_prod, norm_prod, log_prod, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl (fun b _ => by rw [map_sub, hx.cost])
  · intro b hb
    rw [map_sub]
    exact (hx.sep_pos (fun he => ha (by rw [← (mem_fiber h).mp hb, he, restrict_one]))).ne'


lemma localDiff_filter :
    localDiff K e = ∑ b with restrict h b ≠ 1, cost b := by
  have H := Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ.erase 1)
    (restrict h) cost
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at H
  rw [diff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), cost_one, zero_add, ← H]
  exact Finset.sum_congr rfl fun _ ha => (sum_cost_fiber h (Finset.ne_of_mem_erase ha)).symm

lemma localDiff_tower :
    localDiff L e = localDiff K e + ∑ b ∈ fiber h 1, cost b := by
  rw [localDiff_filter h, diff_eq, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not ..).symm

include h in
lemma localDiff_mono : localDiff K e ≤ localDiff L e := by
  rw [localDiff_tower h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => cost_nonneg _))

end OAI.NumberTheory.ShaFiniteness.Ram
