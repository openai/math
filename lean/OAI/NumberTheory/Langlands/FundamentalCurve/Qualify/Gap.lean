module

public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Tensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.Combinatorics.Langlands.ScalesGap
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AFBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Coefficient pad isometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open Combinatorics.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

theorem gap_iso {X Y : R.G} (e : IsoA X Y) (U V : Sb X) :
    gap (e.hom.push U) (e.hom.push V) = gap U V := by
  refine le_antisymm (e.hom.gap_push ..) ?_
  simpa only [← Mor.seq_push, e.hom_inv, Mor.aid_push]
    using e.inv.gap_push (e.hom.push U) (e.hom.push V)

theorem scales_sub {F : AF R.G R.G} {r} (h : F.Scales r) {X : R.G} :
    ScalesGap r (fun U : Sb X => F.sub U) := by
  constructor
  intro U V
  simp only [gap_eq, ← h.exact.sub_sup, Sb.rk_eq, h.sb_mul]
  ring

namespace Pad

open CategoryTheory.Langlands

variable {A B : R.Bundle} (p : Pad A B)

theorem scales : ScalesGap p.rank p.pad := by
  constructor
  intro X Y
  rw [formula, formula, gap_iso]
  exact (scales_sub (tLeft_scales p.carrier.gen)).map_gap _ _

theorem dist_pad (X Y : A.Cut) :
    dist (p.pad X) (p.pad Y) = dist X Y * p.rank :=
  p.scales.map_rdist _ _

theorem nonneg : 0 ≤ p.rank := (len R.G).nonneg _

theorem continuous : Continuous p.pad := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨p.rank,p.nonneg⟩) fun X Y => ?_).continuous
  exact ((p.dist_pad X Y).trans (mul_comm ..)).le

end Pad
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
