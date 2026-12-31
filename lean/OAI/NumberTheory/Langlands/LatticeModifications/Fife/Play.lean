module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Coat
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
import OAI.NumberTheory.Langlands.LatticeModifications.Fife.Raw
import OAI.NumberTheory.Langlands.LatticeModifications.Fife.Ruler

/-!
# Point prices agree at a horizontal seat

Via an actual appointment, assuming access to point pricing
(`Permit`, `Coat`) and the `Core` issuing shine at rank from shine
at the donor. We show the resulting high price really matches that
from the raw rank because both use the point rent (shifted by
reference volume).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fife
open ArithmeticIntersections Arith Solo Supply KH Filter
open scoped _root_.Topology

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] {W : Palace S}
  {P : Pulp W} {g : Face} {j : ℕ} {a : ℚ} {o : P.seat.Opals}

variable {I : Type} {U : UFrame I} {d : Deck U} {m : (P.seat.script.theme I).Records}
  (dim : 0 < S.clock.totalDim) [SprintKit] [Reamp.{0}]
include dim

omit [VelocityKit] [Reamp] in
lemma tariff (fit : P.Fits) (here : P.RankDeck g d m) (slots : g.slots = {j})
    {x A n} (tier : Tier d g 3 x A n) :
    ∀ᶠ i in U.f, P.seat.rate g d m A n i =
      P.vol * P.t.unit W.bg.gears (glyph d A i) :=
  unit (fit.fueled U) rfl dim fit.fits
    (fun _ h => fit.displacement _ (here.sub h)) here.under here.ok slots tier

variable [Serre.Available.{0}] [W.Installed] [Solo.Desk W] {D : Daylight S} {c : Census}

lemma Prices.play {fare} (both : Prices (P := P) P.pol g a o fare)
    (core : Podium.Core W) (v : P.Viable) (here : P.RankDeck g d m)
    {x b} (live : XP.Live g a x b) (pos : 0 < b) : P.seat.Played g d m x b o := by
  have low : Podium.Low P P.pol 0 g o a fare := fun r => both.low r
  have shine := core v.duty low here
  obtain ⟨slot, s⟩ := shine.unary
  refine ⟨(shine.stretch x b live x live.white le_rfl).2 false, ?_⟩
  intro A n tier
  have pr := shine.fee live (Carousel.prism (here.ok.tray.mono fun _ h =>
    congrArg Tray.kit h) tier)
  have raw : Tendsto (fun i => rk (o b (glyph d A i)) / P.seat.rate g d m A n i)
      U.f (𝓝 (P.tariff fare x b)) := by
    apply ((both.raw here.toOnDeck live pos tier).div_const P.vol).congr'
    filter_upwards [tariff dim v.toFits here s tier] with i hi
    rw [hi, div_div, mul_comm]
  simpa only [sub_self] using pr.sub raw

public theorem tunes (core : Podium.Core W)
    (issue : ∀ P : Pulp W, ∃ h : P.act.Warranty W.shop P.l (W.fleet P.p),
      Permit D c h ∧ Coat D h) : FifeTune W D := by
  constructor
  · intro _ _ _ P _ _ _ _ _ _ _ v horn here live pos
    obtain ⟨_, p, ct⟩ := issue P
    obtain ⟨_, both⟩ := prices v.toFits p ct horn
    exact Prices.play dim both core v here live pos
  · intro _ _ _ _ _ _ _ _ _ _ v h s tier
    exact tariff dim v.toFits h s tier

end OAI.NumberTheory.Langlands.LatticeModifications.Fife
