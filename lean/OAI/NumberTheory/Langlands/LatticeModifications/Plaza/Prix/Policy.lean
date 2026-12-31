module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.ProxyPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Outer
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Win
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Posting
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Sasque
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Clear

/-!
# Pricing the center marker in a slim chamber
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale]
  (W : Palace S) [W.Installed] [Payroll W]
  (r : Reservoir) (c : Census) (D : Daylight S)

/-- Site policy for X. Credited fields expose width wages in the slim palette
by precomposing those at the rich palette. Receipt fields at the rich palette;
win fields pricing the marker itself in the slim one. -/
structure Prix : Prop where
  proxy {I : Type} {U : UFrame I} {H : Station W U} {F' K'} :
    H.Site D r → H.Outer D F' K' → ∃ j, H.Proxy F' j
  receipt {I : Type} {U : UFrame I} {H : Station W U}
    {F' K' d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ} :
    H.Site D r → H.Inner D F' K' → H.Top c d κ → b.Far w →
    H.p.Receipt (beta H.g) F' H.θ.pair.y κ c b w H.i
  win {I : Type} {U : UFrame I} {H : Station W U}
    {F' K' u X d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
    [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
    [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
    [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
    [WTBasicAPI H.R] :
    H.Site D r → H.salon.flare.Festival r → H.Inner D F' K' →
    H.p.Thin H.F F' → H.Clear D r true X → H.Top c d κ → b.Far w →
    H.salon.flare.maker.Sasque (H.p.gauge (beta H.g) H.F).width u →
    ∀ mode, H.Win mode X u (H.prix F' mode X b w d κ)
  credited {I : Type} {U : UFrame I} {H : Station W U}
    {F' K' d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
    [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
    [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
    [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
    [WTBasicAPI H.R] :
    H.Site D r → H.Inner D F' K' → H.p.Thin H.F F' → H.Top c d κ → b.Far w →
    ∀ X mode, H.p.Credited H.p.pol H.F mode b w H.i
      (H.slimPosting F' κ X mode) (H.prix F' mode X b w d κ)
  receipt_proxy {I : Type} {U : UFrame I} {H : Station W U}
    {F' K' j d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ} :
    H.Site D r → H.Outer D F' K' → H.Proxy F' j → H.Top c d κ → b.Far w →
    H.p.Receipt (beta H.g) F' H.θ.pair.y κ c b w j
  win_proxy {I : Type} {U : UFrame I} {H : Station W U}
    {F' K' j u X d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
    [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
    [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
    [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
    [WTBasicAPI H.R] :
    H.Site D r → H.salon.flare.Festival r → H.Outer D F' K' → H.Proxy F' j →
    H.p.Thin H.F F' → H.Clear D r true X → H.Top c d κ → b.Far w →
    H.salon.flare.maker.Sasque (H.p.gauge (beta H.g) H.F).width u →
    ∀ mode, H.Win mode X u (H.prixProxy F' j mode X b w d κ)
  credited_proxy {I : Type} {U : UFrame I} {H : Station W U}
    {F' K' j d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
    [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
    [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
    [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
    [WTBasicAPI H.R] :
    H.Site D r → H.Outer D F' K' → H.Proxy F' j → H.p.Thin H.F F' → H.Top c d κ → b.Far w →
    ∀ X mode, H.p.Credited H.p.pol H.F mode b w H.i
      (H.slimPosting F' κ X mode) (H.prixProxy F' j mode X b w d κ)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
