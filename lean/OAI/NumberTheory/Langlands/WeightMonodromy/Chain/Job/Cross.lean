module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Job
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceTransport
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FiniteAPI
public import OAI.NumberTheory.Langlands.EN.Em.EmitterBasic
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CapMetric
import Mathlib.Tactic.LinearCombination

/-!
# Cost comparison from displacement

Paper 7 Lemma K3cost. Here we specialize to the job parameters.
All that matters is a probe shear: the comparison states move by
at most a small tolerance, but one cross combination moves far.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open EN MT

namespace Job

variable (J : Job)

def unit := J.b^2 * J.area
def floorSq := (2 - 1000 * J.ε) * J.unit
def slackSq := (2 - 1001 * J.ε) * J.unit

lemma unit_pos : 0 < J.unit := mul_pos (pow_pos J.bpos _) J.area_pos
lemma slack_pos : 0 < J.slackSq := mul_pos (by linarith [J.tiny]) J.unit_pos

/-- Allowed movement of the comparison states. -/
def tol := Real.sqrt J.floorSq - Real.sqrt J.slackSq

lemma tol_pos : 0 < J.tol :=
  sub_pos.mpr (Real.sqrt_lt_sqrt J.slack_pos.le
    (mul_lt_mul_of_pos_right (by linarith [J.εpos]) J.unit_pos))

lemma after_tol {x d : ℝ} (hx : J.floorSq ≤ x^2) (hn : 0 ≤ x)
    (hd : x ≤ d + J.tol) : J.slackSq ≤ d^2 := by
  have hx' : Real.sqrt J.floorSq ≤ x :=
    (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq hn)
  rw [tol] at hd
  exact (Real.sq_sqrt J.slack_pos.le).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _)

private lemma coeff :
    J.ε * (1 + 1001 * (1 + 2 * J.δ * J.b)^2) ≤
      4 * (J.δ * J.H) * J.X⁻¹ ^ 100 := by
  have h : J.δ * J.b ≤ 1 :=
    (mul_le_mul_of_nonneg_left J.b_le J.δpos.le).trans J.δhi
  have hs : (1 + 2 * J.δ * J.b)^2 ≤ 3^2 :=
    pow_le_pow_left₀ (by linarith [mul_pos J.δpos J.bpos]) (by linarith) _
  calc
    _ ≤ J.ε * (100 * 100) :=
      mul_le_mul_of_nonneg_left (by linarith) J.εpos.le
    _ = 100 * (100 * J.ε) := by ring
    _ ≤ 100 * J.X⁻¹ ^ 102 :=
      mul_le_mul_of_nonneg_left (J.big.mul_ip_le (by norm_num) (by omega)) (by norm_num)
    _ ≤ J.X⁻¹ ^ 101 := J.big.mul_ip_le (by norm_num) (by omega)
    _ ≤ _ := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right
        (J.δlo.trans (le_mul_of_one_le_left (mul_pos J.δpos J.Hpos).le (by norm_num)))
        (J.big.ip_pos _).le

private lemma coefficient :
    (1 + J.ε) * J.unit + 4 * J.δ * J.b^2 * J.goal ≤
      (1 + 2 * J.δ * J.b)^2 * (J.slackSq - J.unit) := by
  have h := mul_le_mul_of_nonneg_left J.coeff J.unit_pos.le
  unfold slackSq unit goal at *
  linear_combination h

private lemma compare_cost {dv dx l : ℝ} (hv : dv ≤ (1 + J.ε) * J.unit)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      J.slackSq - J.unit ≤
        (1-t)^2 * dv + t^2 * dx + 2 * J.b * t * (1-t) * l) :
    J.goal ≤ l + J.δ * dx := by
  let q := 2 * J.δ * J.b
  have hq : 0 < q := mul_pos (mul_pos (by norm_num) J.δpos) J.bpos
  have hd : 0 < 1 + q := add_pos zero_lt_one hq
  have ht := h (q / (1+q)) (div_nonneg hq.le hd.le)
    ((div_le_one hd).mpr (le_add_of_nonneg_left zero_le_one))
  rw [one_sub_div hd.ne',add_sub_cancel_right] at ht
  have ht' : (1+q)^2 * (J.slackSq - J.unit) ≤ dv + q^2 * dx + 2 * J.b * q * l := by
    refine (mul_le_mul_of_nonneg_left ht (sq_nonneg (1+q))).trans_eq ?_
    field_simp
  have he := J.coefficient.trans ht'
  unfold q at he
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * J.δ * J.b^2 from
    mul_pos (mul_pos (by norm_num) J.δpos) (pow_pos J.bpos _))
  linear_combination he + hv

variable {G : Geo finiteKit} {A C : AL} {f : A → C}
  {p q : Em G C} {y : State G A.lab} {u v : Em G A}

/-- Cross comparison through midpoint. -/
private lemma cross
    (hy : miss q y f ≤ J.tol) (hu : miss p u.state f ≤ J.tol)
    (hp : dist q p ^ 2 ≤ J.unit)
    (hl : J.floorSq ≤ miss q u.state f ^ 2) :
    J.slackSq - J.unit ≤ dist y u.state ^ 2 := by
  let g := shear C (A := A.lab) ⟨f,True.intro⟩
  let x₀ := u.state ⊗ₑ p.state
  let x₁ := y ⊗ₑ q.state
  let z := u.state ⊗ₑ q.state
  let m := interp x₀ x₁ (1/2)
  have ht : (0:ℝ) ≤ 1/2 := by norm_num
  have ht' : (1:ℝ)/2 ≤ 1 := by norm_num
  change displacement g x₁ ≤ _ at hy
  change displacement g x₀ ≤ _ at hu
  have hm : displacement g m ≤ J.tol := by
    refine (displacement_interp_le _ _ _ ht ht').trans ?_
    linarith
  have hd : displacement g z ≤ 2 * dist m z + J.tol := by
    linarith [(abs_le.mp (abs_displacement_sub_le g m z)).1]
  have h := J.after_tol hl (miss_nonneg ..) hd
  change J.slackSq ≤ (2 * dist m z)^2 at h
  unfold m x₀ x₁ z at h
  rw [mul_pow, interp_tens, dist_tens_sq, dist_interp_left _ _ ht ht',
    dist_interp_right _ _ ht ht', Em.dist_state,
    dist_comm p q, dist_comm u.state y] at h
  linarith

private lemma compare_interp [FiniteAPI G]
    (hy : Sees u y id) (hv : v ≤ u.translate J.b) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (interp v.state y t) u.state ^ 2 ≤
      (1-t)^2 * dist v.state u.state ^ 2 + t^2 * dist y u.state ^ 2 +
        2 * J.b * t * (1-t) * (lon y - lon u.state) := by
  refine (dist_interp_sq_le _ _ _ ht ht').trans ?_
  have hs := FiniteAPI.sort_dist (A := A) hy hv
  rw [Em.state_translate, dist_comm y (warm _ _),dist_warm_sq,
    dist_comm u.state (warm _ _),dist_warm_self_sq,dist_comm u.state y,
    dist_comm u.state v.state,dist_comm y v.state] at hs
  have h0 := sub_nonneg.mpr ht'
  linear_combination t * (1-t) * hs

/-- Cost comparison (K3). -/
lemma upper_cross [FiniteAPI G]
    (hu : miss p u.state f ≤ J.tol)
    (hv : miss q v.state f ≤ J.tol)
    (hy : miss q y f ≤ J.tol)
    (sees : Sees u y id) (ord : v ≤ u.translate J.b)
    (near_pad : dist q p ^ 2 ≤ J.unit)
    (near : dist v u ^ 2 ≤ (1 + J.ε) * J.unit)
    (far : J.floorSq ≤ miss q u.state f ^ 2) :
    J.goal ≤ bill J.δ y u.state := by
  refine J.compare_cost near (fun t ht ht' => ?_)
  have hm : miss q (interp v.state y t) f ≤ J.tol := by
    have h := disp_interp_le C (A := A.lab) ⟨f,True.intro⟩ v.state q.state y q.state ht ht'
    rw [interp_self] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left hy ht)).trans_eq (by ring))
  exact (J.cross hm hu near_pad far).trans (J.compare_interp sees ord ht ht')

end Job
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
