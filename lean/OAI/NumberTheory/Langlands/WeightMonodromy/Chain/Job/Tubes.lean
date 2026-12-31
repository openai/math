module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Account

/-!
# Transfer tubes

K1. A fee at constant energy throughout the task band. Propagate
through links with a small prescribed shrinkage of the band, using
the sector geometry built into good templates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set

namespace Job

open Template

variable (J : Job)

def err (j : ℕ) := j * drift J.X

lemma err_nonneg (j) : 0 ≤ J.err j := mul_nonneg (Nat.cast_nonneg j) J.big.drift_pos.le

lemma err_step (j) : J.err (j+1) = J.err j + drift J.X := by
  rw [err,Nat.cast_add,Nat.cast_one,add_mul,one_mul,err]

lemma err_margin : J.err J.m ≤ J.margin := calc
  _ ≤ J.X⁻¹ ^ 201 :=
    J.big.mul_ip_le' J.many (show 201 < 500 by decide)
  _ ≤ J.ε / 16 := (le_div_iff₀' (by norm_num)).mpr
    (J.big.mul_ip_le (by norm_num : (16 : ℝ) ≤ 1000) (show 200 < 201 by decide))
  _ ≤ _ := by
    unfold margin
    linarith [mul_le_mul_of_nonneg_left J.wide J.εpos.le]

/-- Radii comfortably within the band. -/
def tube (c : ℝ) (j : ℕ) :=
  Ioo (Real.exp (J.err j) * c) (Real.exp (J.W - J.err j) * c)

variable {c r : ℝ} {j : ℕ}

lemma tube_zero : J.tube c 0 = Ioo c (J.Q * c) := by simp [tube,err,Q]

lemma tube_subset (hc : 0 ≤ c) : J.tube c j ⊆ J.tube c 0 := by
  rw [J.tube_zero,tube,Q]
  exact Ioo_subset_Ioo (le_mul_of_one_le_left hc (Real.one_le_exp (J.err_nonneg j)))
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_self _ (J.err_nonneg j))) hc)

lemma tube_mem {d} (hd : 0 < d) :
    r ∈ J.tube d j ↔
      r / d ∈ Ioo (Real.exp (J.err j)) (Real.exp (J.W - J.err j)) :=
  (and_congr (lt_div_iff₀ hd) (div_lt_iff₀ hd)).symm

lemma tube_inner {u z d e} (hc : 0 < c) (hd : 0 < d)
    (hz : z ∈ J.tube c (j+1))
    (he : |e| ≤ drift J.X)
    (hu : u / d = z / c * Real.exp e) :
    u ∈ J.tube d j := by
  rw [J.tube_mem hd,hu]
  obtain ⟨lo,hi⟩ := (J.tube_mem hc).mp hz
  rw [J.err_step] at lo hi
  obtain ⟨_,_⟩ := abs_le.mp he
  constructor
  · refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right lo (Real.exp_pos _))
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  · refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hi (Real.exp_pos _)) ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith

lemma tube_step (hj : j < J.m)
    {a b g} (ha : a ∈ J.strip j) (hb : b ∈ J.drive) (hg : g ∈ J.strip (j+1))
    {u z} (hr : r + u = z) (he : r * a.2 + u * b.2 = z * g.2)
    (hz : z ∈ J.tube (J.share (j+1)) (j+1)) :
    r ∈ J.tube (J.share j) j ∧ u ∈ J.tube J.β 0 := by
  obtain ⟨e,f,he,hf,er,eu⟩ := J.ht.shares J.many hj ha hb hg hr he
  have _hw := J.big.weight_pos j
  constructor
  · apply J.tube_inner (J.share_pos _) (J.share_pos _) hz he
    rw [er]
    unfold share
    field_simp
  · apply J.tube_subset (j := j) J.βpos.le
    apply J.tube_inner (J.share_pos _) J.βpos hz hf
    rw [eu]
    unfold β share
    field_simp

/-- Tube fee. -/
def line (c : ℝ) (j : ℕ) : ChargeFn :=
  (Prod.snd ⁻¹' J.tube c j).indicator (fun _ => J.Q * J.H)

def ceiling := J.Q * J.H / J.α

lemma ceiling_pos : 0 < J.ceiling :=
  div_pos (mul_pos J.Qpos J.Hpos) J.αpos

lemma prior_le : J.prior ≤ J.ceiling :=
  div_le_div_of_nonneg_right (J.gap.le.trans
    (le_mul_of_one_le_left J.Hpos.le J.Q_ge)) J.αpos.le

lemma line_bounds (x) : J.line c j x ∈ Icc 0 (J.Q * J.H) :=
  have hp := (mul_pos J.Qpos J.Hpos).le
  ⟨indicator_nonneg (fun _ _ => hp) _,
    indicator_le_self' (f := fun _ => J.Q * J.H) (fun _ _ => hp) _⟩

lemma line_tube {x} (h : J.line c j x ≠ 0) : x.2 ∈ J.tube c j :=
  by_contra fun hz => h (indicator_of_notMem (show x ∉ Prod.snd ⁻¹' J.tube c j from hz) _)

lemma line_eq {a} (h : r ∈ J.tube c j) : J.line c j (a,r) = J.Q * J.H :=
  indicator_of_mem (show (a,r) ∈ Prod.snd ⁻¹' J.tube c j from h) _

lemma sound_line (hc : J.α ≤ c) (hc' : c ≤ 1) : SoundFee J (J.line c j) where
  shape := ⟨_,continuous_const,_,isOpen_Ioo.preimage continuous_snd,rfl⟩
  nonneg x := (J.line_bounds x).1
  radial _ _ h := by
    have hr := J.tube_subset (J.αpos.le.trans hc) (J.line_tube h)
    rw [J.tube_zero] at hr
    exact ⟨J.bottom_le.trans (hc.trans hr.1.le), hr.2.le.trans
      ((mul_le_of_le_one_right J.Qpos.le hc').trans (by linarith [J.Qpos]))⟩

lemma step_link (hj : j < J.m) :
    PaysStep (J.strip j) J.drive (J.strip (j+1)) (J.line (J.share j) j) 0
      (J.line (J.share (j+1)) (j+1)) := by
  intro a ha b hb g hg r u z _ _ _ hr he
  rw [Pi.zero_apply,add_zero]
  by_cases hz : J.line (J.share (j+1)) (j+1) (g,z) = 0
  · exact hz.trans_le (J.line_bounds _).1
  rw [J.line_eq (J.tube_step hj ha hb hg hr he (J.line_tube hz)).1]
  exact (J.line_bounds _).2

lemma step_drive (hj : j < J.m) :
    PaysStep (J.strip j) J.drive (J.strip (j+1)) 0 (J.line J.β 0)
      (J.line (J.share (j+1)) (j+1)) := by
  intro a ha b hb g hg r u z _ _ _ hr he
  rw [Pi.zero_apply,zero_add]
  by_cases hz : J.line (J.share (j+1)) (j+1) (g,z) = 0
  · exact hz.trans_le (J.line_bounds _).1
  rw [J.line_eq (J.tube_step hj ha hb hg hr he (J.line_tube hz)).2]
  exact (J.line_bounds _).2

lemma line_init {s} (hc : J.α ≤ c) (z : Xi) (hz : z.1 ∈ s) :
    J.line c 0 (z.1,radius z) ≤ radius z * rect s (J.band c) J.ceiling z := by
  by_cases h : J.line c 0 (z.1,radius z) = 0
  · exact h.trans_le (mul_nonneg (radius_pos z).le
      (indicator_nonneg (fun _ _ => J.ceiling_pos.le) _))
  have hr := J.line_tube h
  rw [J.tube_zero,mul_comm] at hr
  rw [rect,indicator_of_mem (show z ∈ s ×ˢ J.band c from
    ⟨hz,(J.band_mem (J.αpos.trans_le hc)).mpr hr⟩)]
  refine (J.line_bounds _).2.trans ?_
  change J.Q * J.H ≤ radius z * J.ceiling
  exact (mul_div_cancel₀ _ J.αpos.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right (hc.trans hr.1.le) J.ceiling_pos.le)

lemma line_demand (z : Xi) (hz : J.demand z ≠ 0) :
    radius z * J.demand z ≤ J.line (J.share J.m) J.m (z.1,radius z) := by
  have h : z ∈ J.home ×ˢ J.target :=
    by_contra fun hn => hz (indicator_of_notMem hn (fun _ => J.H))
  have hx : radius z ∈ J.tube 1 J.m := by
    obtain ⟨_,_⟩ := h.2
    rw [tube,radius,mul_one,mul_one,mem_Ioo,Real.exp_lt_exp, Real.exp_lt_exp]
    constructor <;> linarith [J.err_margin]
  rw [demand,rect,indicator_of_mem h,J.share_last,J.line_eq hx]
  exact mul_le_mul_of_nonneg_right (J.band_segment J.αle le_rfl (J.target_band h.2)).2 J.Hpos.le

end Job
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
