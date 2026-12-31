module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Point.Echo
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.GapOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Gauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! # Reading a tint through an echoed kernel -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Point

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {X V T : R.Bundle} (x y : Point R)

private theorem send_image (nx : X.Neutral) (nv : V.Neutral) (d : Mor X.obj V.obj) :
    V.Clear (V.fiber d.range) ∧ V.sat (V.fiber d.range) = d.range := by
  have a : NeutralObj d.range.obj := nx.obj.range nv.obj d
  exact ⟨nv.clear_of_neutral a rfl, (nv.isSat_of_neutral a rfl).sat_eq⟩

theorem arrow_spGap (nx : X.Neutral) (nv : V.Neutral) (d : Mor X.obj V.obj)
    (e : Mor V.obj T.obj) (he : e.Epic) :
    x.arrow (d ≫ₐ e) = x.spGap V (V.fiber d.range) (V.map T e).ker := by
  have c := send_image nx nv d
  rw [x.spGap_eq c.1.asRat (V.rational_ker T e), V.sat_ker,c.2,x.read.gap_epi _ he]
  rfl

variable (A : R.Bundle)

local notation "C" => AF.sub (tLeft A.gen)
local notation "B" => A.tensor T

theorem arrow_le_of_echo (na : A.Neutral) (n : (B).Neutral) (nx : X.Neutral)
    (d : Mor X.obj (B).obj)
    (e : Mor T.obj V.obj) (he : e.Epic)
    {u v : T.Cut} (ax : x.Echo T u v) (ay : y.Echo T u v) :
    x.arrow (d ≫ₐ A.obj ◁ₐ e) ≤ y.arrow (d ≫ₐ A.obj ◁ₐ e) +
      dist u (T.map V e).ker * A.rank := by
  have ep : (A.obj ◁ₐ e).Epic := (R.rightExact_left _).map_epic he
  rw [x.arrow_spGap (T := A.tensor V) nx n d _ ep, y.arrow_spGap (T := A.tensor V) nx n d _ ep,
    Bundle.map_tensor, Bundle.map_aid]
  let k := (T.map V e).ker
  have eq : (A.gen ◁ₐ T.map V e).ker = C k := ((R.exact_leftG A.gen).sub_ker _).symm
  rw [eq]
  have tc : A.Clear ⊤ := by rw [Bundle.Clear, Bundle.d_top, na.deg,EReal.coe_zero]
  have c : (B).Clear (C v) := by
    rw [← Sb.top_tensor, Bundle.Clear,
      Bundle.d_tensor tc.asRat ax.clear.asRat, tc, ax.clear, zero_mul,zero_mul,add_zero]
  have c' := (send_image nx n d).1
  apply (x.spGap_triangle _ _ (C v) _).trans
  rw [x.spGap_clear n c' c, ← y.spGap_clear n c' c]
  apply (add_le_add (y.spGap_triangle _ _ (C k) _) le_rfl).trans
  have vk := (T.rational_ker V e).visible
  have vv := ax.clear.asRat.visible
  rw [add_assoc, y.spGap_left A vk vv, x.spGap_left A vv vk, ← add_mul,
    ← y.spGap_congr (y.spDist_self T k) ay.zero, ← x.spGap_congr ax.zero (x.spDist_self T k)]
  gcongr
  · exact R.rank_nonneg _
  · exact (add_le_add (y.spGap_le ..) (x.spGap_le ..)).trans (by
      rw [add_comm]; exact le_rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.Point
