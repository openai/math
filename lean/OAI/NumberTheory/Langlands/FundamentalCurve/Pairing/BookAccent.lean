module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Accent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Library
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.BoardSub

/-! # Placements in the books -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Forms Filter Topology HeckeLFunctions

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}
variable {m : Metering K}

open Sites HeckeLFunctions.Lift

variable [ContinuousConstSMul K.G.Z K.G.Pt] {o : K.G.Retained}

theorem StackBook.accent (h : StackBook m o) :
    m.Accents (fun x => (m.xLeaf o).formsAt (K.g.origin _) x) :=
  Metering.accents h.verse.engraves

theorem CurveBook.accent (h : CurveBook m o) :
    m.Accents (fun x => (m.cLeaf o).formsAt (K.g.board true true _) x) :=
  Metering.accents h.verse.engraves

theorem CurveBook.powerAccent [HaveOmega k] (h : CurveBook m o) (P) :
    m.Accents (fun x => (m.powerLeaf o P).formsAt (K.g.board true true _) x) := by
  intro i
  let u := (P.ctx.coord i).toOne
  let r := K.g.plan u
  let g := K.g.boardSub (res := true) (sep := true) r
  refine ⟨r,fun v => ?_⟩
  let M := (h.setup.powerCoord true o P i).mapping
  let Y := K.g.board true true P.ctx
  let U := (K.g.cSetup true K.s o).family
  have e := (h.powerCoord P i).forms (Legs.single ℝ 0 v)
  change M.gpull _ = (m.powerLeaf o P).forms (K.H.pullLegs u (Legs.single ℂ 0 v)) at e
  rw [Harmonic.pullLegs_single] at e
  change M.gpull _ = (m.powerLeaf o P).forms (Legs.single ℝ i (K.H.pull 1 v)) at e
  rw [Harmonic.pull_one] at e
  change m.Accent _ v (((m.powerLeaf o P).forms _).app Y)
  have rg : (baseMap g).unop = CommAlgCat.ofHom (K.g.map r) :=
    congrArg CommAlgCat.ofHom (K.g.coeff_boardSub r)
  erw [← e,M.gpull_app, ← Γₘ.natural _ g, ← rg]
  have hc := Metering.accent_map (h.verse.engraves (Legs.single ℝ 0 v))
    ((U.hom g).comp (M Y))
  rw [Deco.Hom.omap_comp,Category.comp_id] at hc
  exact hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
