module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Edge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

open IsUltrametricDist

lemma ink_gap {x} (h : IsInk (p := p) x) (hr : Reduces x 0) :
    ‖x‖ ≤ ‖(p.val : QL p)‖ := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (show ‖a‖ < 1 by
    rw [← ink_norm]; exact reduces_zero.mp hr)
  rw [map_mul,map_natCast,norm_mul,ink_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

lemma short {x y : QL p} (hx : ‖x‖ ≤ ‖(p.val : QL p)‖) (hy : ‖y‖ ≤ ‖(p.val : QL p)‖) :
    ‖x*y‖ < ‖(p.val : QL p)‖ := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left (norm_p_pos p) (hx.trans_lt (norm_p_lt_one p)))

variable (hp : 3 ≤ p.val) (hq : q ≠ p) {r : LRes p q} (Y : Lifting r)

include hp

lemma two_mod : (2 : ZMod p) ≠ 0 := by
  simpa using (mt (CharP.cast_eq_zero_iff (ZMod p) p.val 2).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) hp))

lemma two_ne_neg : (2 : ZMod p) ≠ -2 := by
  intro h
  have : (2 : ZMod p)*2 = 0 := by linear_combination h
  exact mul_ne_zero (two_mod hp) (two_mod hp) this

lemma prime_bound {ℓ} (h : Nat.Prime ℓ) : ‖(p.val : QL p)‖ ≤ ‖(ℓ : QL p) * 2‖ := by
  rw [norm_mul,two_red.norm_eq (two_mod hp),mul_one]
  by_cases e : p.val ∣ ℓ
  · rw [← (Nat.prime_dvd_prime_iff_eq p.2 h).mp e]
  rw [norm_nat_unit p e]
  exact (norm_p_lt_one p).le

include hq

omit hp in
lemma gap (hy : Y.Solid) {i} (hi : i ∈ inertia q) (hr : r.rho i = 1) :
    ‖2 - Y.tr i‖ < ‖(p.val : QL p)‖ := by
  have b s t : ‖(Y.rho i - 1) s t‖ ≤ ‖(p.val : QL p)‖ := by
    refine ink_gap ((hy i s t).sub ?_) ?_
    · rw [Matrix.one_apply]; split
      · exact .one
      · exact .zero
    · have e := (Y.reduction i).sub .one
      rw [hr,sub_self] at e
      exact e s t
  rw [Lifting.tr, ← Two.det_sub_one (detY hq Y hi), Matrix.det_fin_two, sub_eq_add_neg]
  exact (norm_add_le_max ..).trans_lt (max_lt (short (b ..) (b ..)) (by
    rw [norm_neg]; exact short (b ..) (b ..)))

lemma no_prime (hy : Y.Solid) {i} (hi : i ∈ inertia q) (hr : r.rho i = 1) :
    ¬ Nat.Prime (orderOf (Y.rho i)) := by
  intro hl
  have h := Two.zero_sum (detY hq Y hi) hl.pos (pow_orderOf_eq_one _)
    (mt orderOf_eq_one_iff.mpr hl.ne_one)
  obtain ⟨j,_,b⟩ := exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr hl.ne_zero) (fun k => 2 - ((Y.rho i)^k).trace)
  rw [Finset.sum_sub_distrib,h,sub_zero,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul, ← map_pow] at b
  exact (prime_bound hp hl).not_gt (b.trans_lt (gap hq Y hy ((inertia q).pow_mem hi j)
    (by rw [map_pow,hr,one_pow])))

lemma solid_one (hy : Y.Solid) (hf : Y.FinIn) {i} (hi : i ∈ inertia q)
    (hr : r.rho i = 1) : Y.rho i = 1 := by
  by_contra h
  obtain ⟨ℓ,hp',hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp h)
  refine no_prime hp hq Y hy ((inertia q).pow_mem hi (orderOf (Y.rho i)/ℓ))
    (by rw [map_pow,hr,one_pow]) ?_
  rw [map_pow,orderOf_pow_orderOf_div (finite_order Y hf hi).orderOf_pos.ne' hd]
  exact hp'

lemma solid_ur (hy : Y.Solid) (hu : r.Ur) (hf : Y.FinIn) : Y.Ur :=
  fun i hi => solid_one hp hq Y hy hf hi (hu i hi)

omit hp hq

/-- All residual periods lift. -/
structure Aligned (M : Mat (QL p)) (A : Mat (ZMod p)) : Prop where
  odd : 3 ≤ p.val
  det : M.det = 1
  det₀ : A.det = 1
  red : MatRed M A
  period (n : ℕ) : A^n = 1 → M^n = 1

include hp hq

lemma aligned {i} (hi : i ∈ inertia q) (h : ∀ n : ℕ, r.rho (i^n) = 1 → Y.rho (i^n) = 1) :
    Aligned (Y.rho i) (r.rho i) :=
  ⟨hp,detY hq Y hi,det hq r hi,Y.reduction _,by simpa only [map_pow] using h⟩

lemma solid_aligned (hy : Y.Solid) (hf : Y.FinIn) {i} (hi : i ∈ inertia q) :
    Aligned (Y.rho i) (r.rho i) :=
  aligned hp hq Y hi (fun n => solid_one hp hq Y hy hf ((inertia q).pow_mem hi n))

lemma wild_aligned {w} (hw : w ∈ wild q) : Aligned (Y.rho w) (r.rho w) :=
  aligned hp hq Y (wild_le_inertia q hw) (fun n => (wild_iff hq Y ((wild q).pow_mem hw n)).mpr)

omit hp hq

namespace Aligned

variable {M : Mat (QL p)} {A : Mat (ZMod p)} (e : Aligned M A)
include e

lemma one : M = 1 ↔ A = 1 :=
  ⟨fun h => e.red.unique (by rw [h]; exact .one), by simpa using e.period 1⟩

lemma power (n : ℕ) : Aligned (M^n) (A^n) := by
  refine ⟨e.odd, by rw [Matrix.det_pow,e.det,one_pow],by rw [Matrix.det_pow,e.det₀,one_pow], ?_,
    fun k => by rw [← pow_mul,← pow_mul]; exact e.period _⟩
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul e.red

lemma minus (h : A = -1) : M = -1 := by
  refine (Two.sq_one e.det (e.period 2 (by rw [h,neg_sq,one_pow]))).resolve_left fun h' =>
    two_ne_neg e.odd ?_
  simpa only [Matrix.trace_neg,Two.tr_one] using congrArg Matrix.trace ((e.one.mp h').symm.trans h)

lemma neg : Aligned (-M) (-A) := by
  refine ⟨e.odd,(Two.det_neg _).trans e.det,(Two.det_neg _).trans e.det₀,e.red.neg, fun n => ?_⟩
  rcases Nat.even_or_odd n with h|h
  · rw [h.neg_pow,h.neg_pow]
    exact e.period _
  rw [h.neg_pow,h.neg_pow,neg_eq_iff_eq_neg,neg_eq_iff_eq_neg]
  exact (e.power n).minus
