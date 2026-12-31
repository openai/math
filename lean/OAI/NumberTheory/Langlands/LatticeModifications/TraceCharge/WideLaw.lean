module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeSalary
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Note
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.API

/-! # The change in charge on all slit widths -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission KH _root_.CategoryTheory
set_option autoImplicit false

/-- Signed trace coefficient. -/
def priceCode (m : ℕ) (y : ℚ) : ℂ := -(y : ℂ) ^ m / m.factorial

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
  [WTProgram s.roster] [ChartChow s.roster.k]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]

variable {Q : (s.g.shape s.g.base).Center}

/-- Supply geometry, pay coupons and create joint W records; see `Quest`
for their availability, uniqueness and complements. -/
structure Opera : Prop where
  armoire : Locker.Armoire s.g r
  fresh {Q : (s.g.shape s.g.base).Center} (t : Locker.Request Q)
      (p : t.Package) (Y : Set (Root s.g)) :
    (t.salon p Y).Stock r → ∀ v,
    ∃ o : Ribbon s.P.out S, (t.salon p Y).pantry.Clear D r s.K s.P.t s.G s.j v o
  quest {ι : Type} [Fintype ι]
      {Q : (s.g.shape s.g.base).Center} (t : ι → Locker.Request Q)
      {v o} (pay : Paid D r s t v o) (z : Visit s) :
    z.foyer.Quest o

/-- Width law at a given state. `vol` arbitrary (positive) choice of
rank units: any reference volume. `mode` up. -/
structure WidthLaw (z : Visit s) (k : Caliber s.g c) (mode : Seal.Mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) : Prop where
  takes : z.foyer.Takes (c := mode) (z.salary k mode C α)
  change {ι : Type} [Fintype ι]
    {Q : (s.g.shape s.g.base).Center} {t : ι → Locker.Request Q}
    {v o} (pay : Paid D r s t v o)
    {x x' : z.foyer.seed} (hx : Oriel.Ordinary x) (hx' : Oriel.Ordinary x')
    (same : x.1.val.width = x'.1.val.width)
    {y} (hy : 0 ≤ y)
    {δ} (hd : δ ∈ Set.Ioc 0 z.H)
    {W₁ W₀}
    {f : W₁ ⟶ z.foyer.ord mode x} {g : W₀ ⟶ z.foyer.ord mode x'}
    (hf : z.foyer.Rune (Finset.univ.sup o) mode x y δ f)
    (hg : z.foyer.Rune (Finset.univ.sup o) mode x' 0 δ g)
    (vol : ℝ) :
    z.invoice k mode vol C α W₁ / (δ : ℂ) -
      z.invoice k mode vol C α W₀ / (δ : ℂ) =
        priceCode (mid S) y / vol * ∑ i, note (t i) (v i) C α

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

