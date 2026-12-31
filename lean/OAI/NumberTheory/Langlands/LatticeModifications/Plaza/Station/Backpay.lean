module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Prix.Policy
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Proxy
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Recalls.FullRecall
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief.Primed
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WidthPayor.Flotilla

/-!
# The royal price at rank earned from width raters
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

theorem prix_self (tour : Solo.Proxy W c) (s : H.Site D r)
    (i : H.Inner D F' K') (top : H.Top c d κ) (thin : H.p.Thin H.F F')
    (mode : Seal.Mode) (X : H.Pulse) (b : U.Branch V) (w : J → ℝ) :
    H.prix F' mode X b w d κ = H.prixProxy F' H.i mode X b w d κ := by
  have g := (tour.cut (i.brief s top) thin).self mode s.fitsX
  let p := reward H.pulp H.salon (beta H.g) F' H.θ.pair.y κ mode b w H.i X.v
  change p ∘ (H.p.rankEntry mode H.F F' H.i).obj =
    p ∘ (H.p.rankProxy mode H.F F' H.i H.i).obj
  rw [g]

variable [WTBasicAPI H.R]
variable [Solo.Desk W] [BareLaw] [Price.InitialAPI] [Lab.BookLaw]
include pay

lemma reward_credited (E : H.p.Brief (beta H.g) F' H.θ.pair.y κ c)
    (covers : H.p.CoversPanel F')
    (far : b.Far w) {i : H.p.SeatPad U}
    (fit : (H.p.patch I).Fits ⊤ F' H.P.face i)
    (mode : Seal.Mode) :
    H.p.Credited H.p.pol F' mode b w i (H.posting F' κ X mode)
      (reward H.pulp H.salon (beta H.g) F' H.θ.pair.y κ mode b w i X.v) := by
  change H.pulp.Brief _ _ _ _ _ at E
  exact (pay.recall E far fit mode).at_price
    (fun e _ => WTBasicAPI.state d.A E.ready _ (E.valid covers)
      H.salon.flare.base.i H.salon.flare.m e)
    (pay.fleet E far fit mode) H.salon.flare.made (fanChip X.v H.P.l)

lemma credited_proxy
    (tour : Solo.Proxy W c)
    (s : H.Site D r) (o : H.Outer D F' K')
    {j : H.p.SeatPad U} (pr : H.Proxy F' j)
    (thin : H.p.Thin H.F F') (top : H.Top c d κ) (far : b.Far w)
    (mode : Seal.Mode) :
    H.p.Credited H.p.pol H.F mode b w H.i
      (H.slimPosting F' κ X mode) (H.prixProxy F' j mode X b w d κ) := by
  have cred := reward_credited (X := X) pay (o.brief top) o.wide far pr.fit mode
  exact (tour.cut (o.brief top) thin).credit far s.fitsX pr.fit pr.le cred

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
