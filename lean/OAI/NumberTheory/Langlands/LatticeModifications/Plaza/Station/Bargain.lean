module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Rooftop
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Backpay
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Hush.Sage
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Credit

/-!
# Buying a rich price on the slim marker hall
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

variable [WTBasicAPI H.R] [Palm.ThriftLaw]
  [BareLaw] [Price.InitialAPI] [Lab.BookLaw] [SealLaw]

include pay s festival outer top shape

theorem win_proxy
    (shop : Overhang W D r c)
    (hush : Hush W D r)
    {j} (proxy : H.Proxy F' j)
    (thin : H.p.Thin H.F F') (clear : H.Clear D r true X)
    (far : b.Far w) :
    H.Win mode X u (H.prixProxy F' j mode X b w d κ) := by
  have cred := reward_credited (X := X) pay (outer.brief top) outer.wide far proxy.fit mode
  obtain ⟨t, cr⟩ := shop.buy_proxy
    (u := H.salon.flare.maker.correction (fun j => duo (u j) 0) (duo 0 (-1)))
    (outer.brief top) thin clear outer.cove s.range_a outer.lt (fun fresh => ⟨
      hush.sage s.viable outer.broad fresh (outer.range s) mode,
      attic pay s festival outer top shape mode fresh⟩)
    far s.fitsX proxy.fit proxy.le cred
  exact ⟨fun _ => ⟨_, _, _, _, _, festival.tour.makerM, cr, rfl⟩,
    cr.origin (reward_valid (P := H.pulp) pay top s.fair.harmonious.stock far s.fitsX
      clear s.range_a mode),
    _, cr⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
