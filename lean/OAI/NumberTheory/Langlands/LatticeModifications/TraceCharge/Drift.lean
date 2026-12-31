module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Rime
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Snowfall
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Floe
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Denom
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Proxy
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Standing
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# Width and rank cost activation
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
  [Good (pt s.roster.k)]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]

variable [Ferry W] [LoftLaw W.B.R.N.op] [CurtainLaw W.B.R.N.op]
    [ChowPointAPI s.roster.k] [ProperCancel (Space s.roster.k)]
    [WTBasicAPI s.roster] [WTInjectAPI s.roster] [PlateauAPI s.roster]

variable [Solo.Desk W] (pay : WidthPayor W D r c) (denom : Denom c s)
include pay denom

lemma salary_floe (k : Caliber s.g c) (mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    Floe (postSalary s k mode C α) (mid S) where
  duty := s.ready.viable.duty
  sub := s.ready.sub
  ne := s.ready.cove.ne
  each hy := by
    obtain ⟨_, hr, ice⟩ := snowfall s pay k mode C α hy
    refine ⟨_, hr, fun H h ↦ ?_⟩
    rw [postSalary_H denom h]
    exact ice (denom.termVisit h)

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

lemma snow_rime [DayLaw] [BookLaw] [SealLaw] [CanvasLaw] [CastLaw]
    [Db.Law] [Price.InitialAPI] [DriveLaw W.B.R.N.op]
    (bias : Bias W c) (proxy : Proxy W c) :
    Rime c s where
  earnsAgain k _ _ _ _ _ _ _ _ _ _ far fit att C α _ q :=
    (salary_floe s pay denom k _ C α).squall far fit att (denom.credited k _ far fit C α) q
      (fun a ↦ denom.credited k _ (q.far a) fit C α)
  thinAgain k _ _ _ _ _ _ _ _ _ _ far _ th fit att C α _ q := by
    have cut := bias.cut (s.brief k) th
    refine ((salary_floe s pay denom k _ C α).trim th cut).squall far ?_ att
      (cut.credit far fit (denom.credited k _ far fit C α)) q
      (fun a ↦ cut.credit (q.far a) fit (denom.credited k _ (q.far a) fit C α))
    exact Theme.Patch.fits ⟨th.sub.trans fit.pal.1, fit.pal.2⟩ fit.in_time fit.works
  proxyAgain k _ _ _ _ _ _ _ _ _ _ far _ th small _ fit le att C α _ q := by
    have cut := bias.cut (s.brief k) th
    exact ((salary_floe s pay denom k _ C α).trim th cut).squall far small att
      ((proxy.cut (s.brief k) th).credit far small fit le (denom.credited k _ far fit C α)) q
      (fun a ↦ (proxy.cut (s.brief k) th).credit (q.far a) small fit le
        (denom.credited k _ (q.far a) fit C α))

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
