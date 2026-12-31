module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Premium
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Maker

/-!
# Calibration and Maker at the stationary slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space
set_option autoImplicit false

lemma exists_branch {I : Type} (U : UFrame I) :
    ∃ (J : Type) (V : UFrame J) (b : U.Branch V) (w : J → ℝ), b.Far w := by
  refine ⟨_, _, .left U (fun _ => UFrame.omega), fun j => (j.2 : ℝ), ?_⟩
  exact .of_forall fun _ _ h =>
    (tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop) h

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

lemma Station.Site.briefY {W : Palace S} {r c D} {I : Type} {U : UFrame I} {H : Station W U}
    (h : H.Site D r) {d κ} (top : H.Top c d κ) :
    H.p.Brief (beta H.g) H.G H.θ.pair.x κ c := by
  have g := h.gate_side false
  exact ⟨top.viable, (h.rank_side false).toOnDeck.sub, top.ordinary, g.slots, g.pins,
    top.cut, top.fits, top.accept⟩

variable [HaveLocale]
  (W : Palace S) [W.Installed] [Payroll W]
  (r : Reservoir) (c : Census) (D : Daylight S)

structure Prize : Prop where
  top {I : Type} {U : UFrame I} {H : Station W U} :
    H.Site D r → ∃ d κ, H.Top c d κ
  receipt {I : Type} {U : UFrame I} {H : Station W U}
    {d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ} :
    H.Site D r → H.Top c d κ → b.Far w →
    H.p.Receipt (beta H.g) H.F H.θ.pair.y κ c b w H.i
  maker {I : Type} {U : UFrame I} {H : Station W U}
    {C X d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
    [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
    [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
    [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k] :
    H.Premium D r C → H.Clear D r true X → H.Top c d κ → b.Far w →
    ∀ mode v, Exchange.Glacier.Maker (H.P.seat.lights X.o I) U H.F H.a H.recd mode H.m v
      (v • H.price mode X b w d κ)
  receiptY {I : Type} {U : UFrame I} {H : Station W U}
    {d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ} :
    H.Site D r → H.Top c d κ → b.Far w →
    H.p.Receipt (beta H.g) H.G H.θ.pair.x κ c b w H.i
  makerY {I : Type} {U : UFrame I} {H : Station W U}
    {C Y d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
    [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
    [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
    [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k] :
    H.Fares D r C → H.Clear D r false Y → H.Top c d κ → b.Far w →
    ∀ mode v, Exchange.Glacier.Maker (H.P.seat.lights Y.o I) U H.G H.a H.recd mode H.m v
      (v • H.priceY mode Y b w d κ)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
