module

public import OAI.NumberTheory.Langlands.Row.RowTest
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Quilted scores

Scores assembled by joining tiles cut × score. Adjoining
an independent summand intertwines with each tile.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Row

open ArithmeticIntersections Arith

variable {R : Arith} [LengthComplete R.G]
    {X Y Z : Row R.B}

def strict (X : Row R.B) (x : R.generic X) (t : ℝ) := (X.toScore x).toScore.gt t

lemma strict_act (e : X.Iso Y) (x : R.generic X) (t) :
    Y.strict (R.generic.act e x) t = e.bdlGen.sub (X.strict x t) := by
  unfold strict Score.gt
  rw [map_iSup]
  refine iSup_congr fun _ => ?_
  rw [map_iSup]
  rfl

lemma ext_strict {x y : R.generic X} (h : ∀ t, X.strict x t = X.strict y t) : x = y :=
  X.toScore.injective (Score2.toScore_injective (Score.ext_gt h))

lemma strict_mul (x : R.generic X) (y : R.generic Y) (t) :
    (X*Y).strict (R.generic.mul x y) t =
      ⨆ s, (X.axes Y).rect (X.test x s) (Y.strict y (t-s)) := by
  rw [strict, toScore_mul, Score2.toScore_tensor]
  exact (X.axes Y).gt_tensor_right _ _ _

lemma bend_rect (x : X.bdl.Cut) (y : Y.bdl.Cut) (z : Z.bdl.Cut) :
    (Iso.mulAssoc X Y Z).bdlGen.sub (((X*Y).axes Z).rect ((X.axes Y).rect x y) z) =
       (X.axes (Y*Z)).rect x ((Y.axes Z).rect y z) := by
  unfold IndepPair.rect
  rw [map_inf,map_inf,map_inf,map_inf]
  rw [← X.test_indicator_one x, ← Y.test_indicator_one y, ← Z.test_indicator_one z]
  simp only [← test_left, ← test_right, ← test_act]
  rw [← R.generic.mul_zero_zero X Y, inf_assoc]
  simp only [LMS.act_mulAssoc]
  rw [LMS.mul_zero_zero]

lemma flap_rect (x : X.bdl.Cut) (y : Y.bdl.Cut) (e : Y.Iso Z) :
    ((Iso.refl X).mul e).bdlGen.sub ((X.axes Y).rect x y) =
      (X.axes Z).rect x (e.bdlGen.sub y) := by
  unfold IndepPair.rect
  rw [map_inf, ← X.test_indicator_one x, ← Y.test_indicator_one y,
    ← test_act, ← test_left, ← test_right, ← test_act, ← test_act]
  simp only [LMS.act_mul, LMS.act_zero, LMS.act_refl]
  rw [test_left,test_right]

variable {ι : Type*}
    {u : ι → X.bdl.Cut} {y : ι → R.generic Y} {f : R.generic (X*Y)}

def Quilt (u : ι → X.bdl.Cut) (y : ι → R.generic Y) (f : R.generic (X*Y)) : Prop :=
  ∀ t, (X*Y).test f t = ⨆ i, (X.axes Y).rect (u i) (Y.test (y i) t)

lemma Quilt.puffed (h : Quilt u y f) (k : R.generic Z) (t) :
    (X*(Y*Z)).strict (R.generic.act (.mulAssoc ..) (R.generic.mul f k)) t =
    ⨆ i, (X.axes (Y*Z)).rect (u i) ((Y*Z).strict (R.generic.mul (y i) k) t) := by
  rw [strict_act,strict_mul]
  unfold Quilt at h
  simp_rw [h,IndepPair.iSup_rect]
  rw [iSup_comm,map_iSup]
  refine iSup_congr fun i => ?_
  rw [map_iSup,strict_mul,IndepPair.rect_iSup]
  exact iSup_congr fun _ => bend_rect ..

lemma Quilt.fixed (h : Quilt u y f) {k : R.generic Z} {e : (Y*Z).Iso (Y*Z)}
    (hy : ∀ i, R.generic.act e (R.generic.mul (y i) k) = R.generic.mul (y i) k) :
    let joint := R.generic.act (.mulAssoc ..) (R.generic.mul f k)
    R.generic.act ((Iso.refl X).mul e) joint = joint := by
  refine ext_strict fun t => ?_
  rw [strict_act,h.puffed,map_iSup]
  refine iSup_congr fun i => ?_
  rw [flap_rect, ← strict_act, hy]

open Filter
open scoped _root_.Topology RankMetric

lemma exists_reel {path : ℝ → X.bdl.Cut} (hp : Antitone path) (hc : Continuous path)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ x : R.generic X, (X.toScore x).toScore.InRange 0 r ∧ ∀ t,
      X.test x t = if t ≤ 0 then ⊤ else if t ≤ r then path t else ⊥ := by
  let q t := if t ≤ 0 then ⊤ else if t ≤ r then path t else ⊥
  have qm : Antitone q := by
    intro s t h
    unfold q
    split_ifs <;> first | exact hp h | exact le_top | exact bot_le | exfalso; linarith
  have ql (t) : Tendsto q (𝓝[<] t) (𝓝 (q t)) := by
    unfold q
    split_ifs with h k
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [ite_eq_left ((le_of_lt hs).trans h)]
    · apply ((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [Ioo_mem_nhdsLT (not_le.mp h)] with s hs
      rw [ite_eq_right hs.1.not_ge,ite_eq_left (hs.2.le.trans k)]
    · apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (not_le.mp k)] with s hs
      rw [ite_eq_right (hr.trans_lt hs.1).not_ge,ite_eq_right hs.1.not_ge]
  have qb : Tendsto q atBot (𝓝 ⊤) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun _ h => (ite_eq_left h).symm)
  have qt : Tendsto q atTop (𝓝 ⊥) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop r] with t ht
    unfold q
    rw [ite_eq_right (hr.trans_lt ht).not_ge,ite_eq_right ht.not_ge]
  let d := Score.ofLimits q qm ql qb qt
  have hd : d.InRange 0 r := by
    constructor
    · intro t
      rw [Score.ge_constant]
      change _ ≤ q t
      unfold q
      split_ifs <;> simp
    · intro t
      rw [Score.ge_constant]
      change q t ≤ _
      unfold q
      split_ifs <;> first | exact le_top | exact bot_le | exfalso; linarith
  exact ⟨X.ofScore ⟨d,Score.Bounded.l2 ⟨_,_,hd⟩⟩, hd, fun _ => rfl⟩

lemma test_shift (x : R.generic X) (s t) : X.test (shift x s) t = X.test x (t-s) := by
  rw [test, toScore_shift]
  exact Score.ge_addConst ..

lemma test_zero (X : Row R.B) (t) : X.test 0 t = if t ≤ 0 then ⊤ else ⊥ := rfl

lemma test_inf (x x' : R.generic X) (t) : X.test (x ⊓ x') t = X.test x t ⊓ X.test x' t := rfl

lemma reel_fixed {path : ℝ → (X*Y).bdl.Cut} {r : ℝ}
    (hf : ∀ t, (X*Y).test f t = if t ≤ 0 then ⊤ else if t ≤ r then path t else ⊥)
    (hp : ∀ t, path t = ⨆ i, (X.axes Y).rect (u i) (Y.test (y i) t))
    {k : R.generic Z} {e : (Y*Z).Iso (Y*Z)}
    (hz : R.generic.act e (R.generic.mul 0 k) = R.generic.mul 0 k)
    (hy : ∀ i, R.generic.act e (R.generic.mul (y i) k) = R.generic.mul (y i) k) :
    let joint := R.generic.act (.mulAssoc ..) (R.generic.mul f k)
    R.generic.act ((Iso.refl X).mul e) joint = joint := by
  refine Quilt.fixed (u := fun o => Option.elim o ⊤ u)
    (y := fun o => Option.elim o 0 (fun i => y i ⊓ shift 0 r)) ?_ ?_
  · intro t
    rw [hf,iSup_option]
    simp only [Option.elim_none,Option.elim_some,test_inf,test_shift,test_zero,
      sub_nonpos]
    split_ifs <;> simp [hp,IndepPair.rect]
  · rintro (_|i)
    · exact hz
    · rw [Option.elim_some,LMS.mul_inf_left,LMS.shift_mul,LMS.act_inf,LMS.act_shift,hz,hy]

end OAI.NumberTheory.Langlands.Row
