module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Trigger
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.HaveApart
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveHeat.HeatAPI
public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.HaveConsole
import OAI.NumberTheory.Langlands.HeckeLFunctions.Mosaic.Transverse
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Ready.Cross
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Ready.MirrorProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue.Valid.VenueProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scaffold
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Flares.Valid.ArrayProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk.DeskAssembly
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.SeedProof
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Dock trigger via mirrors and the detector criterion
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dock

open ArithmeticIntersections Arith FundamentalCurve Pairing Forms Tower Scope
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {k : Type} [Field k]

variable [ActiveAPI] [Paint.Palette] [HavePricing] [HaveHeat]
  [Shadow.HaveConsole] [HaveDiffuse]

theorem family [B.Valid] [T.Valid] [Uncountable k] {n} (M : Mosaic T n)
    (D : M.S.Desk k) : D.Family M.colors := by
  have := M.attained
  have fit i := D.fits (M.valid.beam i)
  refine ⟨M.valid, D.fits M.valid.total, fit, fun i => ?_⟩
  obtain ⟨e,h⟩ := ActiveAPI.active T i
  exact (fit i).warm (M.engine D.scalar e)

variable [GoodModelAPI] [InsertionAPI] [SecantAPI]
  [Overlap.HaveApart] [Axes.Criterion]
  [Transverse.BaseStrongAPI]

public theorem trigger [RankQuotients.{0}] [HasWireRealizations.{0}] : Trigger where
  detect ready mean anchors n hn supply := by
    rename_i B _ _ T _ k _ _ _ _ D m
    refine ⟨ready, Mosaic.exists_mosaic, Fan.Chart.exists_chart hn, fun M C => ?_⟩
    have v : (D.venue M C).Valid := ready.valid_venue (family M _)
    have := M.transverse
    obtain ⟨a,l⟩ := v.exists_law ready.studio
    have s := v.scaffold ready.studio l (ready.shield v)
    refine ⟨v,a,l,s, Axes.Criterion.infra anchors mean s
      ((supply M C v a l).mixed s.law ?_ s.colors)⟩
    intro r hr
    obtain ⟨X,eq⟩ := M.S.sys.exists_mass r hr.le
    exact ⟨M.S.i X, (v.hall.d.size X).trans eq⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dock
