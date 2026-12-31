module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mix.Step.Drizzle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mix.Podium
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Daylight
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Etching

/-! # Payload splices -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}
open LongBridge Lane Kiosk

variable {Z : Type}

namespace Die

variable [GeneralizedBooleanAlgebra Z] {t : Trolley h Z}
variable {v : Arena S (x.machine m)}

namespace Mix
variable {d : D.Die t} {w : D.Gears b n} {u : h.Hull Z}
variable (k : d.Mix w u)


open Deposit Slide
variable [DayLaw] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]
    [KrillLaw] [DepositLaw] [DG.RoofLaw] [CastLaw]

abbrev newX := draft k.pair.rox
abbrev newY := draft k.pair.lox
abbrev wallX := k.xFits.basalt (x := h.ex) (D := D.dx) k.valid.paid.glass
abbrev wallY := k.yFits.basalt (x := h.ey) (D := D.dy) k.valid.paid.glass
abbrev glideX := w.qx.glide k.wallX k.xFits
abbrev glideY := w.qy.glide k.wallY k.yFits

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

abbrev PatchX (a : d.xBay w) (z : w.px.deck.Line) (t₁ : sight k.wallX) :=
  Splice k.glideX t₁ k.xEye (surge D.dx.metal) t.Ω
    ((k.oldX a.x).app a.s) (k.newX.app a)
    (i := k.pegX a) (by exact k.fx a) (by exact Iso.refl _) z

abbrev PatchY (a : d.yBay w) (z : w.py.deck.Line) (t₂ : sight k.wallY) :=
  Splice k.glideY t₂ k.yEye (surge D.dy.metal) t.Ω
    (k.oldY.app a) (k.newY.app a)
    (i := k.pegY a) (by exact k.fy a) (by exact Iso.refl _) z

namespace Step
variable (z : Step d w)
include k

omit [DayLaw] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]
    [KrillLaw] [DepositLaw] [DG.RoofLaw] [CastLaw] in
lemma funded :
    ∃ μ, Assembly t.Ω (t.recipe.k z.bill z.B) μ
      (Stand.due _ _ _ t.recipe t.Ω z.bill z.B).cash :=
  k.collateral.funds _ _ _ (k.xHot z.xok) (k.yHot z.yok)
variable [MintLaw] [BUP.Law] [ResinLaw]

theorem xPatch (t₁ : sight k.wallX) :
    Nonempty (k.PatchX z.i.s z.x t₁) :=
  (z.xBrass k).splice t₁ (z.royalty k) (z.funded k)
    ((k.xLease z.i.s).earns _ (k.xHot z.xok))

theorem yPatch (t₂ : sight k.wallY) :
    Nonempty (k.PatchY z.j.s z.y t₂) :=
  (z.yBrass k).splice t₂ (z.royalty k) (z.funded k)
    (k.earnsY z.j.s _ (k.yHot z.yok))

end Step

variable [MintLaw] [BUP.Law] [ResinLaw]
open _root_.Filter

omit [Serre.Available] [DayLaw] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]
    [KrillLaw] [DepositLaw] [DG.RoofLaw] [CastLaw] [MintLaw] [BUP.Law] [ResinLaw] in
private lemma pullHigh {σ : Type} {j : σ → ℕ} :
    Tendsto (Probe.bundle j) atTop (comap Probe.Line.level (atTop : Filter (σ → ℚ))) :=
  tendsto_comap_iff.mpr tendsto_id

theorem raysX (a : d.xBay w) (t₁ : sight k.wallX) :
    ∀ᶠ z in atTop, Nonempty (k.PatchX a (Probe.bundle _ z) t₁) :=
  (pullHigh.eventually
    (k.ready.other_high d.margin .Y w.qx.good.deck a.s)).mono fun _ hz =>
      Step.xPatch k ⟨a.s,_,a.x,hz,a.ok⟩ t₁

theorem raysY (a : d.yBay w) (t₂ : sight k.wallY) :
    ∀ᶠ z in atTop, Nonempty (k.PatchY a (Probe.bundle _ z) t₂) :=
  (pullHigh.eventually
    (k.ready.other_high d.margin .X w.qy.good.deck a.s)).mono fun _ hz =>
      Step.yPatch k ⟨a.s,a.x,_,a.ok,hz⟩ t₂

end Mix
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
