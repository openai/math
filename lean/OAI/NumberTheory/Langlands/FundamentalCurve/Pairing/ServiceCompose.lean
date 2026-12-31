module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.ServiceFolio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Spot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Struck

/-! # Inscribe the harmonic sections -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]

variable {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]
variable {m : Metering K} {o : K.G.Retained}

private theorem omap_eq {D : Display k} {U : Deco.Family D}
    (x : Γₘ U.O) {X} (f : X ⟶ X) {g} (hg : (baseMap f).unop = g)
    (h : (U.dec X).Hom (U.dec X) g) :
    h.omap (x.app X) = x.app X := by
  subst g
  exact x.natural f

theorem StackService.spot (h : StackService m o) :
    Spot (K.g.xSetup K.s o) (K.g.origin _) (K.full (K.ord 1)) m := by
  refine ⟨_, h.authorized.recovers.plaque ?_⟩
  rintro _ ⟨x,rfl⟩ p hp
  apply omap_eq x ((K.g.stage _).recordChart.step p) _ hp
  rw [Record.Chart.base_step]
  rfl

theorem CurveService.spot (h : CurveService m o) (r) :
    Spot (K.g.cSetup r K.s o) (K.g.board r true _) (K.full (K.ord 1)) m := by
  refine ⟨_, (h.authorized r).recovers.plaque ?_⟩
  rintro _ ⟨x,rfl⟩ p hp
  exact omap_eq x _ (congrArg CommAlgCat.ofHom (K.g.coeff_boardRow _)) hp

variable [CanRate k] [HaveOmega k] [Points.HeightAPI k]

theorem StackService.composed (h : StackService m o) :
    Composed (K.g.xSetup K.s o) (K.g.origin _) (K.full (K.ord 1)) m :=
  h.folio.composed h.spot

theorem CurveService.composed (h : CurveService m o) :
    Composed (K.g.cSetup true K.s o) (K.g.board true true _) (K.full (K.ord 1)) m :=
  h.folio.composed (h.spot false)

theorem CurveService.powerComposed (h : CurveService m o) (P : Permission K.G.Z) :
    Composed (K.g.powerSetup true K.s o P) (K.g.board true true _) (K.full (K.ord P.n)) m := by
  have : NeZero P.n := ⟨P.pos.ne'⟩
  exact composed_of_struck (fun i => h.enabled.bridge_board.struck h.enabled.valid
    h.composed (h.setup.powerCoord true o P i).mapping)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
