module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Proper
import OAI.Algebra.Order.MultiplicationBounds

/-!
# One-pole coordinates

For any level, functions with a single simple pole at
the cusp infinity are coordinates in the rational function sense.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open Polynomial

/-- Single simple pole. -/
structure Pencil (N : ℕ) (t : X) : Prop where
  mem : t ∈ full N
  far_eq : far t = notch N
  only (w) (hw : XPlace w) (hp : 1 < w t) : Agree (full N) w far

variable {N : ℕ} [NeZero N] {t x : X} {K : Subfield ℂ} {w : AbsoluteValue X ℝ}

lemma Pencil.pole (h : Pencil N t) : 1 < far t := h.far_eq.symm ▸ notch_gt N

lemma Pencil.poly [Weighted] (h : Pencil N t) (hx : x ∈ full N)
    (hbound : ∀ w, XPlace w → w t ≤ 1 → w x ≤ 1) :
    ∃ p : Polynomial ℂ, aeval t p = x := by
  apply polynomial_pole (fun y => y ∈ full N ∧ ∀ w, XPlace w → w t ≤ 1 → w y ≤ 1)
    t h.far_eq (fun _ hy => hy.1) _ _ ⟨hx,hbound⟩
  · rintro y ⟨hy,hb⟩ c n
    refine ⟨sub_mem hy (mul_mem (constX_mem_full ..) (pow_mem h.mem _)),
      fun w hw ht => ?_⟩
    rw [sub_eq_add_neg]
    refine (hw.nonarch ..).trans (max_le (hb w hw ht) ?_)
    rw [w.map_neg,map_mul,map_pow]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hw.trivial_le c) (pow_nonneg (w.nonneg _) _)
      (pow_le_one₀ (w.nonneg _) ht)
  · rintro y ⟨hy,hb⟩ hfar
    simp_rw [eq_comm (b := y)]
    exact constant fun w hw =>
      (le_or_gt (w t) 1).elim (hb w hw) (fun hp => (h.only w hw hp hy).mpr hfar)

/-- One-pole conclusion, also for poles elsewhere. -/
structure Coordinate (N : ℕ) (t : X) : Prop where
  mem : t ∈ full N
  transc : Transcendental ℂ t
  poly (x : X) (hx : x ∈ full N) (h : ∀ w, XPlace w → w t ≤ 1 → w x ≤ 1) :
    ∃ p : Polynomial ℂ, aeval t p = x

lemma coordinate_by_rotation [Weighted] (ht : t ∈ full N)
    {γ : SG} (h : Pencil N (sgAct γ t)) : Coordinate N t where
  mem := ht
  transc hall := by
    obtain ⟨c,rfl⟩ := const_of_alg hall
    have hp := h.pole
    rw [sgAct,ratAct_const] at hp
    exact (far_const_le _).not_gt hp
  poly x hx hb := by
    obtain ⟨p,hp⟩ := h.poly (sgAct_full hx γ) (fun w hw => hb _ (turn_place hw γ))
    let i : X →ₐ[ℂ] X := { sgAct γ with commutes' := ratAct_const _ }
    exact ⟨p, i.injective ((aeval_algHom_apply i t p).symm.trans hp)⟩

namespace Coordinate

variable [Weighted]

omit [NeZero N] in
lemma polynomial (h : Coordinate N t) (ht : t ∈ based K) (hx : x ∈ fiber N K)
    (hb : ∀ w, XPlace w → w t ≤ 1 → w x ≤ 1) :
    ∃ p : Polynomial ℂ, Here K p ∧ x = aeval t p := by
  obtain ⟨p,rfl⟩ := h.poly x hx.1 hb
  exact ⟨p,here_of_eval ht h.transc hx.2,rfl⟩

omit [NeZero N] in
private lemma clear_aux (h : Coordinate N t) (hx : x ∈ full N) {s : Set (Set X)} (hs : s.Finite)
    (hc : ∀ w, XPlace w → w t ≤ 1 → closedUnit (full N) w ∉ s → w x ≤ 1) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ x * aeval t p ∈ (aeval (R := ℂ) t).range := by
  induction s, hs using Set.Finite.induction_on generalizing x with
  | empty =>
    refine ⟨1,one_ne_zero,?_⟩
    rw [map_one,mul_one]
    exact h.poly x hx (fun w hw ht => hc w hw ht (Set.notMem_empty _))
  | @insert u s _ _ ih =>
    by_cases hex : ∃ w, XPlace w ∧ w t ≤ 1 ∧ closedUnit (full N) w = u
    swap
    · exact ih hx (fun w hw ht hw' =>
        hc w hw ht (not_or.mpr ⟨fun e => hex ⟨w,hw,ht,e⟩,hw'⟩))
    obtain ⟨w,hw,ht,rfl⟩ := hex
    obtain ⟨c,lt⟩ := residue hw ht
    have grow := (tendsto_pow_atTop_nhds_zero_of_lt_one (w.nonneg _) lt).const_mul (w x)
    rw [mul_zero] at grow
    obtain ⟨n,hn⟩ := (grow.eventually_lt_const zero_lt_one).exists
    let q := (Polynomial.X - C c)^n
    have hq : aeval t q = (t - constX c)^n := by rw [map_pow,map_sub,aeval_X,aeval_C]
    have hm := mul_mem hx (eval_full h.mem q)
    obtain ⟨p,hp,eq⟩ := ih hm (fun v hv vt nv => by
      by_cases e : closedUnit (full N) v = closedUnit (full N) w
      · rw [(Agree.ball_iff.mp e) hm,map_mul,hq,map_pow]
        exact hn.le
      rw [map_mul,hq,map_pow]
      refine OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hc v hv vt (not_or.mpr ⟨e,nv⟩)) (pow_nonneg (v.nonneg _) _)
        (pow_le_one₀ (v.nonneg _) ?_)
      rw [sub_eq_add_neg]
      apply (hv.nonarch ..).trans
      rw [v.map_neg]
      exact max_le vt (hv.trivial_le c))
    exact ⟨q*p, mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hp,
      by rw [map_mul,← mul_assoc]; exact eq⟩

lemma rational (h : Coordinate N t) (ht : t ∈ based K) (hx : x ∈ fiber N K) :
    ∃ p q : Polynomial ℂ, Here K p ∧ Here K q ∧ q ≠ 0 ∧ x = aeval t p / aeval t q := by
  apply descend_rat ht h.transc hx.2
  by_cases e : x = 0
  · exact ⟨1,one_ne_zero,by rw [e,zero_mul]; exact zero_mem _⟩
  exact h.clear_aux hx.1 (finite_support N e) (fun w hw _ hmem =>
    not_lt.mp fun gt => hmem ⟨w,⟨hw,gt.ne'⟩,rfl⟩)

end Coordinate

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
