module

public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.Assembly.Density
public import OAI.NumberTheory.RankCircuits.Assembly.HParam
public import OAI.NumberTheory.RankCircuits.Assembly.Limits

noncomputable section

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open Param Square St

@[internal] def Dial.law (D : Dial) : HDist D.Arc :=
  HDist.uniform (HFinset.univ D.Arc) (by
    have p : 0 < (D.n:ℝˢ) := by trop [D.large]
    standardize with p
    exact ⟨⟨0,by exact_mod_cast p⟩,by simp⟩)

namespace Strip

variable (q : Strip) (D : Dial)

lemma density_mean :
    hexpect D.law (fun a => density (q.arc D a)) = std (q.hor/q.vol) := by
  have r : q.hor/q.vol = q.invWidth/q.ℓ := by
    rw [hor,vol,mul_div_mul_left _ _ q.amp_pos.ne']
  have m := q.arc_sum_density D
  simp_rw [arc_ell] at m
  rw [r,std_div,←m]
  have h := q.pos
  standardize
  rw [FProb.eval_uniform,FMeasure.eval_count,←Finset.sum_mul]
  simp only [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_fin]
  rw [show ∀ a n : ℝ, a*(q.ℓ/n)/q.ℓ = a/n by intros; field_simp]

lemma base_le (a : D.Arc) : std q.s ≤ (q.arc D a).a := by
  rw [← q.slot_a 1]
  exact (HB.subset.mp (q.arc_subset D a 1)).1

/-- Per-arc slanted point of normalized phase input `z`. -/
@[internal] def bias (z : ℝˢ) (a : D.Arc) :=
  z / hsqrt (q.arc D a).a

@[internal] def slant (p : Param) (z : ℝˢ) (a : D.Arc) : HParam :=
  HParam.shear (std p) (q.bias D z a)

/-- Average squared model distance to the stationary `y`. -/
@[internal] def curve (r : ℝ) (z : ℝˢ) (p s : Param) :=
  hexpect D.law (fun a => HParam.dsq (std r) (q.slant D p z a) (std s))

lemma bias_sq (z) (a) :
    z^2 * density (q.arc D a) ≤ q.bias D z a ^ 2 ∧
    q.bias D z a ^ 2 ≤ z^2 / std q.s := by
  have h := (density_bounds (q.arc D a)).2.1
  have s := q.base_le D a
  standardize with h s
  have p := q.s_pos
  rw [div_pow,sq_sqrt (p.le.trans s)]
  refine ⟨(le_div_iff₀ (p.trans_le s)).mpr ?_, by gcongr⟩
  rw [mul_assoc,mul_comm _ (_ : Band).a]
  exact mul_le_of_le_one_right (sq_nonneg _) h

lemma bias_zero {z} (hz : z ≺ 1) (a) : HasSt (q.bias D z a) 0 := by
  have p := q.s_pos
  shadow_part ℝˢ at p
  exact HasSt.zero.of_approx (by trop [(q.bias_sq D z a).2])

lemma curve_st {z} (hz : z ≺ 1) (r p s) : HasSt (q.curve D r z p s) (dsq r p s) := by
  change _ =ₐ[2] std _
  rw [← hexpect_const D.law (std _)]
  unfold curve hexpect
  apply heval_aeq
  · simp; trop
  · legal
  · legal
  intro a _
  have b := HParam.shear_near (near_std p) (q.bias_zero D hz a)
  rw [shear_zero] at b
  exact HParam.dsq_near (.of_std r) b (near_std s)

lemma curve_step (r p z) :
    q.curve D r z p p ≤ std (2 * exp (p.v-p.h)) * (z^2/std q.s) := by
  rw [← hexpect_const D.law (_*_)]
  unfold curve hexpect
  apply heval_mono
  · legal
  · legal
  intro a
  have h := (q.bias_sq D z a).2
  standardize with h
  rw [dsq_comm]
  exact (dsq_shear_le ..).trans (mul_le_mul_of_nonneg_left h (by positivity))

open Tally

lemma curve_gain {r : ℝ} (G : Gear r) {z} (hz : z ≺ 1) :
    std G.g * (z^2 * std (q.hor/q.vol)) ≤ std G.m / 2 *
      (q.curve D r z (Param.x r G.m 0) (y G.v) -
       q.curve D r z (Param.x r G.m 0) (Param.x r G.m G.v) -
       std (dsq r (Param.x r G.m G.v) (y G.v))) := by
  rw [← q.density_mean D]
  unfold curve
  focus_sum
  intro a
  have m : HoldsSet {t | G.g * t^2 ≤ gain r G.m G.v t} (q.bias D z a) :=
    (near_real.mpr (q.bias_zero D hz a)).mem G.bracket
  have l := (q.bias_sq D z a).1
  standardize with m l
  exact le_trans (mul_le_mul_of_nonneg_left l G.hg.le) m
