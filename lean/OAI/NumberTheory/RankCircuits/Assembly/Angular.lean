module

public import OAI.NumberTheory.RankCircuits.Assembly.Flats

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

namespace Param

/-- Diagonal test point for activation. -/
def diagTest : Param := ⟨-1,1,0,0⟩

/-- Suitable for the square root of an integrated squared-hinge function,
or a single-hinge function. -/
structure Profile (r : ℝ) (F : Param → Param → ℝ → ℝ) : Prop where
  shear : ∀ p q k u, F (p.shear k) (q.shear k) u = F p q u
  stretch : ∀ p q t, 1 ≤ t → ∀ u, F p (p.chord q t) (t*u) = t * F p q u
  lip : ∀ p q p' q' u, |F p q u - F p' q' u| ≤ ρ r p p' + ρ r q q'

def run (t : ℝ) : Param := ⟨-t,t,0,0⟩

theorem run_eq (t) : run t = chord (y 0) diagTest t := by
  simp [run,chord,y,diagTest,row,SPD.chord_hv,ofRow]

variable {r : ℝ} {F : Param → Param → ℝ → ℝ}

private theorem speeds (u v : Vec) (hn : u.1 ≠ v.1)
    (hs : ∑ k, u.1 k = ∑ k, v.1 k) :
    ∃ i j, i ≠ j ∧ ∃ w > (0:ℝ), v.1 i-u.1 i = -w ∧ v.1 j-u.1 j = w := by
  obtain ⟨i,hi⟩ : ∃ i, u.1 i ≠ v.1 i := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := exists_ne i
  rw [sum_two hj,sum_two hj] at hs
  rcases hi.lt_or_gt with h|h
  · exact ⟨j,i,hj, v.1 i-u.1 i, by cash, by cash, rfl⟩
  · exact ⟨i,j,hj.symm, v.1 j-u.1 j, by cash, by cash, rfl⟩

private theorem hv_bound (a b θ : ℝ) :
    ∃ C, ∀ t ≥ (0:ℝ),
      (SPD.hv (a+t) (b-t) θ).dsq (SPD.hv t (-t) 0) ≤ C := by
  refine ⟨a^2 + b^2 + 2 * (exp ((b-a)/2) * θ^2), fun t ht => ?_⟩
  apply le_trans (SPD.dsq_hv_le ..)
  have e : exp ((b-t-(a+t)+-t-t)/2) ≤ exp ((b-a)/2) := exp_le_exp.mpr (by cash)
  cash

theorem parallel (r : ℝ) {p q : Param}
    (h : p.θ ≠ q.θ) (hc : p.c = q.c) (hd : p.row.logdet = q.row.logdet) :
    ∃ w > (0:ℝ), dsq r p q = 2 * w^2 ∧
      ∃ k C, ∀ t ≥ (0:ℝ), ρ r ((chord p q t).shear k) (run (t*w)) ≤ C := by
  obtain ⟨g,hg,u,v,rfl,rfl⟩ := exists_flat_generic h
  change u.2 = v.2 at hc
  simp only [flat,row_ofRow,SPD.logdet_flat,add_right_inj] at hd
  obtain ⟨i,j,hij,w,hw,hi,hj⟩ := speeds u v (fun he => h (by rw [Prod.ext he hc])) hd
  refine ⟨w,hw,?_,?_⟩
  · rw [dsq_flat,sum_two hij]
    cash
  obtain ⟨k,a,b,θ,hk⟩ := chart hg hij
  obtain ⟨C,hC⟩ := hv_bound (a+u.1 j) (b+u.1 i) θ
  refine ⟨k, √(C + r/2 * (0-u.2)^2), fun t ht => ?_⟩
  apply sqrt_le_sqrt
  rw [chord_flat,dsq,← SPD.dsq_pull _ _ SPD.swapXY,hk]
  have e : (run (t*w)).row.pull SPD.swapXY = SPD.hv (t*w) (-(t*w)) 0 := SPD.swap_hv_zero ..
  rw [e]
  apply add_le_add
  · refine le_of_eq_of_le ?_ (hC (t*w) (by cash))
    congr 2 <;> simp <;> cash
  · change r/2 * (0-((1-t)*u.2+t*v.2))^2 ≤ _
    rw [show (1-t)*u.2+t*v.2 = u.2 by cash]

theorem Profile.angular (P : Profile r F) {p q : Param}
    (h : p.θ ≠ q.θ) (hc : p.c = q.c) (hd : p.row.logdet = q.row.logdet) :
    ∃ w > (0:ℝ), dsq r p q = 2*w^2 ∧
      ∀ u, F p q (w*u) = w * F (y 0) diagTest u := by
  obtain ⟨w,hw,hpq,k,C,hC⟩ := parallel r h hc hd
  refine ⟨w,hw,hpq, fun u => ?_⟩
  by_contra hu
  have hp : 0 < |F p q (w*u) - w * F (y 0) diagTest u| := abs_pos.mpr (sub_ne_zero.mpr hu)
  obtain ⟨t,ht,htw,htc⟩ :=
    ((eventually_ge_atTop 1).and
      (((tendsto_id.atTop_mul_const hw).eventually (eventually_ge_atTop 1)).and
       ((tendsto_id.atTop_mul_const hp).eventually
        (eventually_gt_atTop (ρ r (p.shear k) (y 0) + C))))).exists
  dsimp at htw htc
  have hl := (P.lip (p.shear k) ((chord p q t).shear k) (y 0) (run (t*w)) (t*(w*u))).trans
    (add_le_add_right (hC t (by cash)) _)
  rw [P.shear, P.stretch _ _ _ ht, run_eq, ←mul_assoc t w u, P.stretch _ _ _ htw] at hl
  cash

theorem shear_lower (r : ℝ) (p : Param) (k) :
    (1-ρ r p (p.shear k)) * (2 * exp (p.v-p.h) * k^2) ≤ dsq r p (p.shear k) := by
  have e : p.row.defect (p.shear k).row = 2 * exp (p.v-p.h) * k^2 := by
    simp [SPD.defect_trace,row,shear,SPD.trace_ratio_hv]
    ring
  have h := p.row.defect_le (p.shear k).row
  have d : dsq r p (p.shear k) = p.row.dsq (p.shear k).row := by simp [dsq,shear]
  rw [d,ρ,d,← SPD.dist_eq]
  rw [e] at h
  have l := add_one_le_exp (-dist p.row (p.shear k).row)
  rw [exp_neg] at l
  cash [exp_pos (dist p.row (p.shear k).row), exp_pos (p.v-p.h),
    p.row.dsq (p.shear k).row]

theorem shear_origin (r k : ℝ) :
    dsq r (y 0) ((y 0).shear k) ∈ Set.Icc (2*k^2 - 4*|k|^3) (2*k^2) := by
  have h := shear_lower r (y 0) k
  have u := dsq_shear_le r (y 0) k
  rw [show (y 0).v-(y 0).h = 0 by simp [y], exp_zero,mul_one] at h u
  refine ⟨?_,u⟩
  have l : ρ r (y 0) ((y 0).shear k) ≤ 2*|k| := by cash unfold [ρ]
  cash [sq_abs k]
