module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.QualifyTurn
public import OAI.NumberTheory.Langlands.TimeGroup.Back

/-!
# Visibility of cover members
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {A : B.R.N} {Y : (B.R.ofN A).Cut}

theorem Member.visible (h : Member D A Y) (hd : IsCover B D) :
    (B.R.ofN A).Visible Y := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨X, _, r, k⟩ := h.code hd he
  exact ⟨X,r,k⟩

theorem scale_back_lim {K : Type} [Group K] (z : TimeGroup K) :
    Tendsto (fun n => scale (z * tauBack n)) atTop (𝓝 0) := by
  simpa [scale_mul, scale_tauBack] using
    Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (scale z)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
