module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Address
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
Sheets for scalar layers.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace ArithmeticIntersections.Arith.Place

variable {R : Arith} (v : R.Place)

public theorem shadow_path {s : ℝ} (hs : 0 ≤ s) :
    R.unit.shadow (v.path (-s)) =
      v.lineUnit.hom.push (v.step (-s) 0).range := by
  let f := v.step (-s) 0 ≫ₐ v.lineUnit.hom
  have hm : (v.lineBundle (-s)).map R.unit f = aid _ := by
    dsimp only [f]
    rw [Bundle.map_seq _ (v.lineBundle 0),
      map_lineUnit_hom, map_step _ (neg_nonpos.mpr hs), Mor.aid_seq]
    rfl
  have k := (R.unit.shadow_reframe (v.lineBundle (-s)) (IsoA.refl _) f hm).2
  rwa [Form.reframe_refl, form_lineBundle, show f = _ from rfl, Mor.range_seq] at k

public def quotShadowPath {s : ℝ} (hs : 0 ≤ s) :
    IsoA (R.unit.shadow (v.path (-s))).quot (v.window (-s) 0) := by
  apply (v.lineUnit.hom_epic.seq (R.unit.shadow (v.path (-s))).proj_epic).iso
    (v.windowProj_epic (-s) 0)
  rw [Mor.ker_seq, Sb.ker_proj, v.shadow_path hs, v.lineUnit.hom_monic.pull_push]
  exact (v.windowProj_short (neg_nonpos.mpr hs)).exact.range

end ArithmeticIntersections.Arith.Place

namespace FundamentalCurve.Lines

open ArithmeticIntersections Arith

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {R : Arith} (L : Lines G R)
  (U : Profile.Cell G) (hU : 0 < U.size)

public def sheetBox {s : ℝ} (hs : 0 ≤ s) :
    IsoA (L.sheet (U.layer s)) ((L.box U hU).window (-s) 0) := by
  rw [sheet, ← L.negative_box U hU hs]
  exact (L.box U hU).quotShadowPath hs

public theorem deg_sheet (p : Profile G) : R.deg (L.sheet p) = p.mass := by
  rw [sheet, R.deg_quot, R.unit.deg_shadow (L.negative_le p), L.deg_negative]
  rw [show R.deg R.unit.obj = 0 from R.deg_unit, zero_sub, neg_neg]

end FundamentalCurve.Lines
end OAI.NumberTheory.Langlands
