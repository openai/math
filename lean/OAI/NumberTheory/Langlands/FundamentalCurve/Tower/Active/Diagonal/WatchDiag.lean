module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchDark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Beacon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.DiagDark
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SeeDark
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic

/-!
# Diagonal observations in the product
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {X Y : B.R.N}
    (e : T.Active y)
    [ActiveTapeAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [e.Valid]
    (d : e.Diagonal) [d.Good] {i : J}
    (A : T.Atlas) [A.Valid] {F : Filter (Profile T.K)} {w : ℝ}
    [PenaltyAPI] [e.R.Ambient]

variable {e}

theorem Diagonal.watches_kernel
    (hi : i ≠ y) (hw : 0 < w) (hF : F ≤ A.label.source.focusing w 1)
    (p : Profile T.K) (X : B.R.N) :
    e.Watches A F hw.le ((e.F.bundle X).dark (d.negative i hi p))
      ((T.prod J).ten.cyl X (A.kernel i hw.le p)) :=
  e.watches_dark A hw hF (A.kernel_const hi hw.le p)
    ((d.nearDark A hi hw p).filter_mono hF) X

theorem Diagonal.beacon_kernel
    (hi : i ≠ y) (hw : 0 < w) (hF : F ≤ A.label.source.focusing w 1)
    (p : Profile T.K) :
    (e.atlas A).label.source.Beacon F w (d.negative i hi p)
      (e.cut (A.kernel i hw.le p)) := by
  refine ((d.nearDark A hi hw p).filter_mono hF).beacon (e.penalty A hw hF)
    (e.kernel_clear A hi hw.le p) ?_
  rw [Lines.deg_negative, ← sub_eq_add_neg, e.rk_cut, A.rk_kernel]
  exact mul_le_mul_of_nonneg_left (le_max_left ..) A.tapeValid.mult_pos.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
