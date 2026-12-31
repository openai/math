module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Arena
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeRegime

/-! # Trace-law schemas -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  (D : Daylight S) (r : Reservoir) (c : Census)
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  (G₀ : Face) (K : Set S.clock.Color)

section
variable {I : Type} (z : Union.Foyer s.P I)

/-- Venue credential and ready supply of joint records. -/
structure Staged : Prop extends Arena s z where
  quest {ι : Type} [Fintype ι]
      {Q : (s.g.shape s.g.base).Center} (t : ι → Locker.Request Q)
      {v o} (pay : PaidAt D r s z.G K t v o) :
    z.Quest o

/-- Trace claim at a venue.

A schema with charge and invoice placeholders, specialized in `SilhouetteRegime`.
We want any positive reference volume; for simplicity we quantify over all real `vol`.
-/
structure Poster (mode : Seal.Mode)
    (salary : (z.V mode).C.Obj → ℂ) (invoice : ℝ → (z.V mode).C.Obj → ℂ)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) : Prop where
  takes : z.Takes (c := mode) salary
  change {ι : Type} [Fintype ι]
    {Q : (s.g.shape s.g.base).Center} {t : ι → Locker.Request Q}
    {v o} (pay : PaidAt D r s z.G K t v o)
    {x x' : z.seed} (hx : Oriel.Ordinary x) (hx' : Oriel.Ordinary x')
    (same : x.1.val.width = x'.1.val.width)
    {y} (hy : 0 ≤ y)
    {δ} (hd : δ ∈ Set.Ioc 0 z.H)
    {W₁ W₀}
    {f : W₁ ⟶ z.ord mode x} {g : W₀ ⟶ z.ord mode x'}
    (hf : z.Rune (Finset.univ.sup o) mode x y δ f)
    (hg : z.Rune (Finset.univ.sup o) mode x' 0 δ g)
    (vol : ℝ) :
    invoice vol W₁ / (δ : ℂ) -
      invoice vol W₀ / (δ : ℂ) =
        priceCode (mid S) y / vol * ∑ i, note (t i) (v i) C α

end

structure TokenLaw (mode : Seal.Mode)
    {I : Type} {U : UFrame I} (i : s.P.SeatPad U)
    (salary : ((s.P.seat.years I).venue U mode G₀ i.data).C.Obj → ℂ)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) : Prop where
  takes :
    IsCharge (C := ((s.P.seat.years I).venue U mode G₀ i.data).C.triCat) salary
  gap {Q : (s.g.shape s.g.base).Center} (t : Locker.Request Q) (p : t.Package)
    (Y : Set (Root s.g)) (stock : Stock r s t p Y)
    {v o} (pay : s.P.Punch D r (t.salon p Y).pantry K G₀ s.j v o)
    {x : ((s.P.seat.years I).scene U G₀ i.data).seed.Obj} (hx : Oriel.Ordinary x)
    {y} (hy : 0 ≤ y) :
    Oriel.gap (s.P.seat.years I) U (s.P.seat.dials I) (fun _ => S.clock.totalDim)
      mode G₀ i.data x (XP.brow (s.P.seat.lights o I) i.data y)
      salary =
      priceCode (mid S) y / s.P.vol * note t v C α

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
