module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-! # Existence of long chambers seeing nearly generic gaps. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
open Filter MeasureTheory ArithmeticIntersections Arith
open scoped Ac

variable [RankQuotients.{0}] {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
variable {R : Arith} {v : Place R}
variable (s : Specialization v) [s.Good] {F : TFun C R.B}
variable (f : S.Emb (R.wireOver F))
variable [IsDense R] [Excess R] [EvalRank] [RedSpTensor] [ChamberGrade]

theorem exists_long (x y : S.pred X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∃ e : v.Eval, dist x y - ε ≤
      dist ((chamber e s f d).sp x) ((chamber e s f d).sp y) / d := by
  obtain ⟨D,hD⟩ := excessMap_wide (A := F.bundle X) (B := F.bundle X) (aid _)
    (isCompact_singleton (x := (f x,f y))) (half_pos (half_pos hε))
  filter_upwards [eventually_ge_atTop (D/v.weight), eventually_gt_atTop 0] with d h hd
  have w : width (-d) 0 = d := by simp [width, hd.le]
  have low := hD s (-d) 0 (by rw [w]; exact (div_le_iff₀' v.weight_pos).mp h) _ _ rfl
  rw [Specialization.excessMap_aid, Specialization.excess, w] at low
  let a := s.ppSp (-d) 0 (X := F X) (f x)
  let b := s.ppSp (-d) 0 (X := F X) (f y)
  let obj := (a ⊓ b).obj
  have er : R.rank (f x ⊓ f y).obj = rk (x ⊓ y) := by
    rw [← f.app_inf]
    exact f.rk_app _
  have bound : v.len obj < d * rk (x ⊓ y) + d * (ε/2) := by
    change v.len obj - d * R.rank (f x ⊓ f y).obj ≤ _ at low
    rw [er] at low
    linarith only [low, mul_pos hd hε]
  have loc : v.IsLocal obj := (v.isLocal_reduce ..).of_monic (Sb.incl_monic _)
  obtain ⟨e,he⟩ : ∃ e : v.Eval, e.len obj ≤ d * rk (x ⊓ y) + d * (ε/2) := by
    by_contra! hw
    have le := integral_mono (integrable_const _) (v.integrable_len obj)
      (fun e => (hw e).le)
    rw [integral_const, probReal_univ, one_smul, v.integral_len loc] at le
    exact bound.not_ge le
  have g := chamber_good e s f d
  refine ⟨e, (le_div_iff₀ hd).mpr ?_⟩
  let p := chamber e s f d
  have q : rk (p.sp x ⊓ p.sp y) = e.len obj := by
    change rk (e.Q (-d) 0 a ⊓ e.Q (-d) 0 b) = _
    rw [← RawPP.Hom.app_inf]
    exact (e.Q (-d) 0).len_app _
  rw [dist_eq_rdist, dist_eq_rdist]
  unfold rdist gap
  rw [g.rk_sp, g.rk_sp, max_eq_left hd.le, inf_comm y, inf_comm (p.sp y), q]
  linarith only [he]

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
