module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungPointTool

/-!
# Tangent-only scoring laws at a wandering point
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

namespace Far

variable [Stations L] {p : L.Pt} (hp : ¬ IsCompact (MulAction.orbit L.Z p))
include hp

open Classical in
theorem formula (hf : (s L).rat f) :
    (s L).depth p f =
      if (s L).StrictAt p f then if (s L).q p 0 f = 0 then ⊤ else 0 else ⊥ := by
  obtain ⟨u,-,rfl⟩ := hf
  rw [far_depth L p hp]
  split
  next h =>
    have hf := (strictAt_lift ..).mpr h
    rw [ite_eq_left hf,← zero_rank L,rank_tan hf]
  next h => rw [ite_eq_right (mt (strictAt_lift ..).mp h)]

omit [Stations L] in
theorem flat (hf : (s L).rat f) (t) :
    (s L).q p t f = (s L).q p 0 f := by
  obtain ⟨u,-,rfl⟩ := hf
  rw [far_q L p hp,far_q L p hp]

variable {L}

private theorem bot (hf : (s L).rat f) (h : ¬ (s L).StrictAt p f) : (s L).depth p f = ⊥ := by
  rw [formula L hp hf,ite_eq_right h]

private theorem active (hf : (s L).StrictAt p f) :
    (s L).depth p f = if (s L).q p 0 f = 0 then ⊤ else 0 := by
  rw [formula L hp hf.rat,ite_eq_left hf]


theorem tensor_pair {V} {g : Mor Z V} (hf : (s L).rat f) (hg : (s L).rat g)
    (h : (s L).depth p f ≠ ⊥) (k : (s L).depth p g ≠ ⊥) :
    (s L).depth p (f ⊗ₐ g) = (s L).depth p f + (s L).depth p g := by
  have a := by_contra (mt (bot hp hf) h)
  have b := by_contra (mt (bot hp hg) k)
  rw [active hp (product_point a b).1,(product_point a b).2,active hp a,active hp b]
  split_ifs <;> simp_all only [mul_eq_zero,or_self,or_true,true_or,not_true_eq_false,
    EReal.top_add_top,add_zero,zero_add]

theorem whisker (hf : (s L).rat f) (hz : 0 < room L Z) :
    (s L).depth p (f ▷ₐ Z) = (s L).depth p f := by
  have w := wr_point p hf Z
  simp only [formula L hp (rat_wr' hf Z),formula L hp hf,w.2,
    mul_eq_zero,hz.ne',or_false]
  classical
  exact if_congr (w.1 hz) rfl rfl


variable [Dial.Normal L]

theorem neg (hf : (s L).rat f) :
    (s L).depth p (-f) = (s L).depth p f := by
  by_cases h : (s L).StrictAt p f
  · rw [active hp (strict_neg h),q_neg h,active hp h]
  · rw [bot hp hf h,bot hp (rat_neg hf)]
    exact fun k => h (neg_neg f ▸ strict_neg k)


theorem add {g : Mor X Y} (hf : (s L).rat f) (hg : (s L).rat g) :
    min ((s L).depth p f) ((s L).depth p g) ≤ (s L).depth p (f+g) := by
  by_cases a : (s L).StrictAt p f
  swap
  · rw [bot hp hf a]; exact (min_le_left ..).trans bot_le
  by_cases b : (s L).StrictAt p g
  swap
  · rw [bot hp hg b]; exact (min_le_right ..).trans bot_le
  have c := strict_add a b
  rw [active hp a,active hp b]
  split
  next h =>
    split
    next k =>
      rw [active hp c,ite_eq_left]
      · exact le_top
      · exact le_antisymm ((q_add a b 0).trans (by rw [h,k,zero_add])) (q_nonneg c _)
    exact (min_le_right ..).trans c.ok
  exact (min_le_left ..).trans c.ok


theorem seq {g : Mor Y Z} (hf : (s L).rat f) (hg : (s L).rat g) :
    (s L).depth p f + (s L).depth p g ≤ (s L).depth p (f ≫ₐ g) := by
  by_cases a : (s L).StrictAt p f
  swap
  · simp [bot hp hf a]
  by_cases b : (s L).StrictAt p g
  swap
  · simp [bot hp hg b]
  have c := strict_seq a b
  by_cases h : (s L).q p 0 (f ≫ₐ g) = 0
  · rw [active hp c,ite_eq_left h]
    exact le_top

  have k := lt_of_le_of_ne (q_nonneg c _) (Ne.symm h)
  rw [active hp a,ite_eq_right (k.trans_le (q_seq a b 0).1).ne',
      active hp b,ite_eq_right (k.trans_le (q_seq a b 0).2).ne',zero_add]
  exact c.ok

end Far

variable {L} [Stations L]

theorem q_eq_zero {p : L.Pt} (hf : (s L).StrictAt p f) {t : ℝ} (ht : 0 < t) :
    (s L).q p t f = 0 ↔ t ≤ (s L).depth p f := by
  obtain ⟨u,h,rfl⟩ := hf.rat
  exact ((Stations.reads p h).prof.pos ht hf.ok).symm

theorem q_of_nonpos {p : L.Pt} (hf : (s L).rat f) {t : ℝ} (ht : t ≤ 0) :
    (s L).q p t f = (s L).q p 0 f := by
  obtain ⟨u,h,rfl⟩ := hf
  rw [obs_q L p h,Dial.speed_neg _ ht,obs_zero L p h]

theorem depth_zero [Dial.Normal L] (p : L.Pt) : (s L).depth p (0 : Mor X Y) = ⊤ := by
  by_contra k
  obtain ⟨t,g,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr k)
  have h := (clear_strict (clear_zero L (X := X) (Y := Y))).strictAt p
  apply g.not_ge
  exact (q_eq_zero h (EReal.coe_pos.mp (h.ok.trans_lt g))).mp (le_antisymm
    ((q_le h.rat _ _).trans ((zero_rank L _).mpr rfl).le) (q_nonneg h _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
