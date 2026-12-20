module

public import OAI.NumberTheory.RankCircuits.Assembly.Route

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


open Square Window

/-- Mean inverse frequency under log measure. -/
@[internal] def density (I : HB) := (I.a⁻¹ - I.b⁻¹) / I.ell

lemma density_mul (I : HB) :
    density I * I.ell = I.a⁻¹ - I.b⁻¹ :=
  div_mul_cancel₀ _ I.ell_pos.ne'

lemma density_bounds (I : HB) :
    0 < density I ∧ I.a * density I ≤ 1 ∧ 1 ≤ I.b * density I := by
  standardize
  have h := log_le_sub_one_of_pos (div_pos I.pos' I.pos)
  have t := one_sub_inv_le_log_of_pos (div_pos I.pos' I.pos)
  exact ⟨div_pos I.mu_pos I.ell_pos, by
    rw [← mul_div_assoc,div_le_one I.ell_pos,mul_sub,mul_inv_cancel₀ I.pos.ne']
    rw [inv_div,div_eq_mul_inv I.a] at t
    exact t, by
    rw [← mul_div_assoc,one_le_div I.ell_pos,mul_sub,mul_inv_cancel₀ I.pos'.ne']
    rw [← div_eq_mul_inv]
    exact h⟩


lemma density_scale (I : HB) (c : ℝˢ) (hc : 0 < c) :
    density (I.scale c) = density I / c := by
  standardize with hc
  change (I.scale c).mu / _ = (I.mu / _) / _
  rw [Band.ell_scale _ hc,Band.mu_scale _ hc]
  ring

lemma density_right (I : HB) (h : 2 * I.ell ≤ 1) :
    I.b * density I ≤ 1 + 2 * I.ell := by
  have k : I.b ≤ (1+2*I.ell)*I.a := by
    standardize with h
    rw [← div_le_iff₀ I.pos, show I.b/I.a=exp I.ell from
      (exp_log (div_pos I.pos' I.pos)).symm]
    have t := add_one_le_exp (-I.ell)
    rw [exp_neg] at t
    cash [exp_pos I.ell,I.ell_pos]
  calc
    _ ≤ ((1+2*I.ell)*I.a) * density I :=
      mul_le_mul_of_nonneg_right k (density_bounds I).1.le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by trop) (density_bounds I).2.1

lemma exp_st {x : ℝˢ} {a : ℝ} (h : HasSt x a) : HasSt (hexp x) (exp a) := by
  apply tiny_of_le_real
  intro c hc
  obtain ⟨δ,hδ,t⟩ := Metric.continuousAt_iff.mp
    (continuous_exp.continuousAt (x:=a)) c hc
  have w : |x - std a| < std δ := by
    shadow_part ℝˢ at hδ
    trop
  change |hexp x - std (exp a)| ≤ std c
  standardize with w
  exact (t w).le

lemma fence_st {x l : ℝˢ} {a : ℝ} (hx : HasSt x a) (hl : 0 < l ∧ l ≺ 1) :
    HasSt (fence x l).a (exp a) ∧ HasSt (fence x l).b (exp a) ∧
      HasSt (density (fence x l)) (exp (-a)) := by
  have sa : HasSt (fence x l).a (exp a) := fence.a hl.1 ▸ exp_st hx
  have sb : HasSt (fence x l).b (exp a) := fence.b hl.1 ▸ exp_st (by trop)
  refine ⟨sa,sb,?_⟩
  have hm : HasSt ((fence x l).b * density (fence x l)) 1 := by
    have s := fence.ell (x:=x) hl.1
    have t := density_right (fence x l) (by trop only [hl,s])
    refine HasSt.one.of_approx ?_
    trop only [t,s,hl,(density_bounds (fence x l)).2.2]
  simpa only [mul_div_cancel_left₀ _ (fence x l).b_pos.ne',one_div,exp_neg] using
    hm.div sb (exp_pos a).ne'

namespace Strip
variable (q : Strip) (D : Dial)

def posArc (a : D.Arc) := (q.mesh D).place a + q.x

lemma arc_st (a) :
    HasSt (q.arc D a).a (exp (q.posArc D a)) ∧
    HasSt (q.arc D a).b (exp (q.posArc D a)) ∧
    HasSt (density (q.arc D a)) (exp (-q.posArc D a)) :=
  fence_st (((q.mesh D).shadow a).add (.of_std _)) (q.mesh D).short

lemma arc_sum_density :
    hsum (fun a => density (q.arc D a) * (q.arc D a).ell) = std q.invWidth := by
  simp_rw [density_mul,arc,Mesh.arc,fence.a (q.mesh D).short.1,fence.b (q.mesh D).short.1]
  have hn := (q.mesh D).npos
  standardize with hn
  rw [FMeasure.eval_count]
  rename_i n
  let f (i : ℕ) := (exp (i * (q.ℓ/n) + q.x))⁻¹
  convert! (Fin.sum_univ_eq_sum_range _ n).trans (Finset.sum_range_sub' f n) using 1
  · refine Finset.sum_congr (by ext;simp) (fun i _ => ?_)
    simp [f,add_mul,add_right_comm]
  · simp [invWidth,s,f,mul_div_cancel₀ _ hn.ne',add_comm]
