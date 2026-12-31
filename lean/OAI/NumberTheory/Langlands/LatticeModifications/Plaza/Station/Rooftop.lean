module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Prix.Policy
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Overhang
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Uniform
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Lace
import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Sasque.Sheer

/-!
# Uniform credit in width through Sasque
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall AG AG.Space Filigree XP Emission
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

variable [HaveLocale] [W.Installed] [Payroll W]
  {D : Daylight S} {r : Reservoir} {c : Census}
  (pay : Payor W D r c)

variable {H}
  {F' : Face} {K' : Set S.clock.Color}
  {X : H.Pulse} {d : Diadem H.g} {κ : Crown d}
  {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R]

variable [ChartChow H.R.k] [Solo.Desk W]
  {u : (H.g.shape H.g.base).Panel → H.F → ℝ}
  (s : H.Site D r) (festival : H.salon.flare.Festival r)
  (outer : H.Outer D F' K')
  (top : H.Top c d κ)
  (shape : H.salon.flare.maker.Sasque (H.p.gauge (beta H.g) H.F).width u)
  (mode : Seal.Mode)

include pay s festival outer top shape

theorem attic [Palm.ThriftLaw] {o'}
    (clear : H.salon.pantry.Clear (o := H.p.out) D r K' H.t F' H.θ.pair.y X.v o') :
    H.p.Attic F' H.a o' mode
      (Lab.Venue.promote (H.F.hem F')
        (H.salon.flare.maker.correction (fun j => duo (u j) 0) (duo 0 (-1))))
      (H.posting F' κ X mode) := by
  have comm x :
      (H.p.gauge (beta H.g) F').width (H.F.extendTo F' x) =
      (H.p.gauge (beta H.g) H.F).width x := by
    funext i
    erw [Pulp.gauge_width, Pulp.gauge_width, Pulp.panels_extendTo _ outer.sub]
  obtain ⟨v, lift, promote⟩ := shape.sheer comm (outer.wide.surj _)
  rw [promote]
  obtain ⟨σ, aligned⟩ := s.fair.harmonious.stock.valid.ready X.v
  have E := outer.brief top
  have useable := E.cut.usable
  have valid := E.valid outer.wide
  have trade (n) := festival.ready.trade d.A σ n useable κ.epoch
  have makes := festival.amber.makes d.A _ σ useable κ.epoch valid
  have coin : d.A.D.Coin (X.v.coin H.P.l) := ⟨X.v.clopen_coin _, X.v.fixed_coin _⟩
  obtain ⟨small, eq⟩ := is_fanChip X.v H.P.l
  obtain ⟨t, h⟩ := Palm.uniform_credit (tariff S.clock.totalDim)
    trade κ.epoch.armed valid makes festival.tour.makerH lift coin small
  refine ⟨t, fun w hw => ?_⟩
  unfold posting
  rw [← eq, Pulp.localWage mode hw]
  have act := E.viable.duty.actDeck_terminal E.sub E.ne hw
  exact h (pay.grant E hw act clear aligned (outer.range s) mode mode)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
