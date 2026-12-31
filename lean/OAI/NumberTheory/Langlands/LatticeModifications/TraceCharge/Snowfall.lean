module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeSalary
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.FerryLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Icicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.LoftLaw.Loft
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTInjectAPI.InjectAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Harvest
import OAI.NumberTheory.Langlands.LatticeModifications.Sleet
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Standing
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Stage

/-!
# Rich width receipts
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false
open DG Cryos Denouement

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  {D : Daylight S} {r : Reservoir} {c : Census}
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [WTProgram s.roster]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]

variable [Ferry W] [LoftLaw W.B.R.N.op] [CurtainLaw W.B.R.N.op]
    [ChowPointAPI s.roster.k] [ProperCancel (Space s.roster.k)]
    [WTBasicAPI s.roster] [WTInjectAPI s.roster] [PlateauAPI s.roster]

lemma snowfall (pay : WidthPayor W D r c) (k : Caliber s.g c) (mode : Seal.Mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C)
    {y} (hy : s.G.cone.Pos y) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : Visit s,
      Icicle Rush.frame ((s.P.film s.P.pol).years (fun _ ↦ z.H)) (.id W.B.R.N.op)
        mode s.G z.m (z.salary k mode C α) (mid S) y L := by
  have a : k.d.A.WTReady := ⟨inferInstance, k.k.epoch.body, k.cut.usable.portrait⟩
  have valid := (s.brief k).valid s.panel
  have sc := Ordnance.scaffold a.body k.k.epoch.armed valid
  obtain ⟨L, hL, snow⟩ := harvest Rush.frame (s.P.script.theme Rush.Index) mode (.id W.B.R.N.op)
    (i := ()) (n := mid S)
    (fun _ _ ↦ WTBasicAPI.state _ a _ valid ..)
    (fun _ _ ↦ WTInjectAPI.injectBound _ a _ valid ..)
    hy C α (tariff S.clock.totalDim)
  refine ⟨_, hL, fun z ↦ ?_⟩
  have issued := pay.issued (s.brief k) z.wide z.act
  refine snow _ _ _ (pay.paysWidth (s.brief k) z.wide z.act mode)
    (issued.lights mode).staffed fun h _ _ ok ↦ ?_
  exact issued.toPage.sleet sc k.k.epoch.armed.policy h (Ferry.lease s.P.toDonor s.P.pol) ok

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
