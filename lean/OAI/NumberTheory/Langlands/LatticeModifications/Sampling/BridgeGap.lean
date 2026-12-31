module

public import OAI.AlgebraicGeometry.Langlands.Ban
import OAI.AlgebraicGeometry.Langlands.Berk.Connected
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-! # Polynomial gap on a connected curve -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open Berk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

lemma bridge_gap [IsDomain A] (f : Ban K A) (z : A →ₐ[K] K)
    (hz : ‖Ban.eval z f‖ < 1) {r : ℝ} (hr : r < 1)
    (h : ∀ x, ‖Ban.eval x f‖ < 1 → ‖Ban.eval x f‖ ≤ r)
    (y : A →ₐ[K] K) : ‖Ban.eval y f‖ < 1 := by
  have := connectedSpace K A
  obtain ⟨s,rs,hs⟩ := exists_between hr
  have pos := lt_of_le_of_lt ((norm_nonneg _).trans (h _ hz)) rs
  obtain ⟨n,a,g,u⟩ := Ban.approx f s pos
  have e (x) : pt x a = ‖g x‖ ^ (ringExpChar K ^ n) := by
    rw [pt_apply, ←(u x).1,norm_pow]
  let d := ringExpChar K ^ n
  have sp : s ^ d < 1 := pow_lt_one₀ pos.le hs (pow_ne_zero _ (expChar_pos K _).ne')
  have lo (x) (k : ‖Ban.eval x f‖ < 1) : pt x a ≤ s ^ d := by
    have t := IsUltrametricDist.dist_triangle_max (g x) (Ban.eval x f) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (g x)] at t
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (t.trans (max_le (u x).2 ((h x k).trans rs.le))) _
  have hi (x) (k : ¬‖Ban.eval x f‖ < 1) : 1 ≤ pt x a := by
    rw [e]
    apply one_le_pow₀
    have t := IsUltrametricDist.dist_triangle_max (Ban.eval x f) (g x) 0
    rw [dist_zero_right,dist_zero_right] at t
    exact (le_max_iff.mp ((not_lt.mp k).trans t)).resolve_left
      (not_le.mpr ((u x).2.trans_lt hs))
  have c : Continuous (fun w : Berk A => w a) := by fun_prop
  by_contra ny
  obtain ⟨t,l,r⟩ := exists_between sp
  obtain ⟨w,e⟩ := intermediate_value_univ (pt z) (pt y) c
    ⟨(lo z hz).trans l.le,r.le.trans (hi y ny)⟩
  have gap : w a ≤ s ^ d ∨ 1 ≤ w a := (denseRange_pt (K := K)).induction_on w
    ((isClosed_le c continuous_const).union (isClosed_le continuous_const c))
    (fun x => or_iff_not_imp_left.mpr (fun h => hi x (mt (lo x) h)))
  change w a = t at e
  rw [e] at gap
  exact r.not_ge (gap.resolve_left l.not_ge)


lemma bridge_poly [IsDomain A] (a b : Ban K A) (m : ℕ) (z : A →ₐ[K] K)
    (hz : ‖Ban.eval z (a * b)‖ < 1)
    (h : ‖(a*b)^m * (1 + a*b)‖ < 1) :
    ‖a^m‖ ≤ ‖a^m * (1 + a*b)‖ := by
  let f := a * b
  have one x (hx : ‖Ban.eval x f‖ < 1) : ‖Ban.eval x (1 + f)‖ = 1 := by
    rw [map_add,map_one,← dist_zero_right,
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist (y := Ban.eval x f)]
    · rw [dist_zero_right,dist_eq_norm,add_sub_cancel_right,norm_one,max_eq_left hx.le]
    · rw [dist_zero_right,dist_eq_norm,add_sub_cancel_right,norm_one]
      exact hx.ne'
  have h1 : ‖f^m * (1+f)‖ < (1:ℝ)^m := by rwa [one_pow]
  have k := (continuous_id'.pow m).continuousWithinAt
    (s := Set.Iio (1 : ℝ)) (lt_mem_nhds h1)
  obtain ⟨r,r1,r0,l⟩ := (Filter.Eventually.and eventually_mem_nhdsWithin
    (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)) k)).exists
  have all := bridge_gap f z hz r1 (fun x hx => by
    by_contra! lt
    have b := (Ban.norm_eval_le x _).trans_lt (show ‖f^m * (1+f)‖ < r^m from l)
    rw [map_mul,norm_mul,one x hx,mul_one,map_pow,norm_pow] at b
    exact b.not_ge (pow_le_pow_left₀ (le_of_lt r0) lt.le _))
  apply (Ban.norm_le_iff (norm_nonneg _)).mpr
  intro x
  have h := Ban.norm_eval_le x (a^m * (1+f))
  rwa [map_mul,norm_mul,one x (all x),mul_one] at h

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
