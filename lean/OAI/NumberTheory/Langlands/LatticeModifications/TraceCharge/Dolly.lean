module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SilhouetteSalary

/-! # Skinny pad reader at width and proxy charge at both levels -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  (s : Siting W) (G₀ : Face)

/-- Width pad. -/
abbrev Siting.Lead := (s.P.script.theme Rush.Index).Pad Rush.frame

/-- Width reader, not requiring a layout for the ambient palette. -/
structure Dolly where
  wa : s.P.act.Warranty W.shop s.P.l (W.fleet s.P.p)
  i : s.Lead
  H : ℝ
  wide : 1 ≤ H
  fit : (s.P.target Rush.Index).Fits ⊤ G₀ s.P.face i

variable {s G₀} (z : Dolly s G₀)

abbrev Dolly.foyer : Union.Foyer s.P Rush.Index :=
  ⟨z.wa, Rush.frame, {z.i.card}, G₀, z.i.data, z.H⟩

/-- Proxy reader, a viable later pad (now for the ambient palette)
and a license to visit there. -/
structure Dolly.Authorizes (j : s.Lead) : Prop where
  fit : (s.P.target Rush.Index).Fits ⊤ s.G s.P.face j
  le : z.i.tempo ≤ j.tempo
  act : s.P.ActDeck s.G {j.card} j.data (fun _ => z.H)

abbrev Dolly.visit {j : s.Lead} (h : z.Authorizes j) : Visit s :=
  ⟨{j.card}, j.data, z.H, z.wide, h.act, z.wa⟩

variable [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W] {c : Census}

abbrev Dolly.walk (mode : Seal.Mode) (j : s.Lead) :=
  (bareDepot W.bg.N.op mode).walk z.foyer.years (s.P.target Rush.Index) G₀ s.P.face z.i j

variable
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]

def Dolly.salary {j : s.Lead} (h : z.Authorizes j)
    (k : Caliber s.g c) (mode : Seal.Mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  (z.visit h).salaryAt G₀ k mode C α ∘ (z.walk mode j).obj

variable (s G₀)

abbrev Siting.rankWalk (mode : Seal.Mode)
    {I : Type} {U : UFrame I} (i j : s.P.SeatPad U) :=
  (bareDepot W.bg.N.op mode).walk (s.P.seat.years I) (s.P.patch I) G₀ s.P.face i j

abbrev Siting.rankProxy (mode : Seal.Mode)
    {I : Type} {U : UFrame I} (i j : s.P.SeatPad U) :=
  s.rankWalk G₀ mode i j ≫ (s.P.seat.years I).next U mode G₀ j.data s.G j.data

def rankProxySalaryAt (k : Caliber s.g c) (mode : Seal.Mode)
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) (w : J → ℝ) (i j : s.P.SeatPad U)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  rankSalary s k mode b w j C α ∘ (s.rankProxy G₀ mode i j).obj

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
