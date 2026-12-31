module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Outer
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.ProxyPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.AbbeyLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Gale

/-!
# Paying the fee for the marker

Here are norm-bound and probe credentials we want for the X charge of the
Exchange formula (§101), at a fixed station.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space DG Pair.Illum

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} [Db.Law]
  {I : Type} {U : UFrame I} (H : Station W U)

/-- Our certificate for a marker. In particular:

* A Gale (thus a norm bound).
* With a mount as specified here, there's also a Gale with identity actor
  (i.e., taking the parameter `j` of Gale to be an identity), and we have HC
  for that identity. That's for use towards deformation probes even if the original actor lacked HC.
-/
structure MarkerAward (G : Face) (mode : Seal.Mode) (χ : (H.p.chapel G H.i mode).C.Obj → ℂ) :
    Prop where
  laud : H.p.Laud G H.i mode χ
  gale : Cryos.Gale H.star mode H.p.ask G H.P.face H.i H.P.seat.dress.m.wire χ H.m
  bora (x : StarFinder H.star U G H.recd mode) {e : Spool H.star U} :
    Mount e x.focus →
    let j := TFun.id H.star.H
    Cryos.Bora H.star mode H.p.ask G H.P.face H.i j χ (fun _ ↦ χ) ∧ j.HC

variable {H} in
omit [VelocityKit] in
lemma MarkerAward.earned {G : Face} {mode : Seal.Mode}
    {χ : (H.p.chapel G H.i mode).C.Obj → ℂ} (self : H.MarkerAward G mode χ)
    (x : StarFinder H.star U G H.recd mode) {e : Spool H.star U} (k : Mount e x.focus) :
    let j := TFun.id H.star.H
    Cryos.Gale H.star mode H.p.ask G H.P.face H.i j χ H.m ∧ j.HC := by
  obtain ⟨b, hc⟩ := self.bora x k
  exact ⟨self.gale.cloak b, hc⟩

variable [HaveLocale] [W.Installed] [Payroll W]
  [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]

/-- Granting the certificate at the markers of Prize and Prix (`mode.up`).

* `x`, `y`: use the inputs of Prize.
* `slim`, `proxy`: to apply at the markers of Prix, use the `Maker` property
  also furnished there.
-/
structure MarkerThrift (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  x {C X d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ} {mode : Seal.Mode} :
    H.Premium D r C → H.Clear D r true X → H.Top c d κ → b.Far w → mode.up →
    ∀ v : ℝ, H.MarkerAward H.F mode (v • H.price mode X b w d κ)
  y {C Y d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ} {mode : Seal.Mode} :
    H.Fares D r C → H.Clear D r false Y → H.Top c d κ → b.Far w → mode.up →
    ∀ v : ℝ, H.MarkerAward H.G mode (v • H.priceY mode Y b w d κ)
  slim {F B X d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
      {mode : Seal.Mode} {v : ℝ} :
    H.Site D r → H.Inner D F B → H.p.Thin H.F F →
    H.Clear D r true X → H.Top c d κ → b.Far w → mode.up →
    let χ := v • H.prix F mode X b w d κ
    Exchange.Glacier.Maker (H.P.seat.lights X.o I) U H.F H.a H.recd mode H.m v χ →
    H.MarkerAward H.F mode χ
  proxy {F B j X d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
      {mode : Seal.Mode} {v : ℝ} :
    H.Site D r → H.Outer D F B → H.Proxy F j → H.p.Thin H.F F →
    H.Clear D r true X → H.Top c d κ → b.Far w → mode.up →
    let χ := v • H.prixProxy F j mode X b w d κ
    Exchange.Glacier.Maker (H.P.seat.lights X.o I) U H.F H.a H.recd mode H.m v χ →
    H.MarkerAward H.F mode χ

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
