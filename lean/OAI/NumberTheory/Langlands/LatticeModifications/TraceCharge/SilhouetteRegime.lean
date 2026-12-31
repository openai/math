module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Dolly

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission KH _root_.CategoryTheory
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

/-- Supply geometry, pay coupons and create records (for a family of plaques);
see `Quest` for their availability, uniqueness and other properties. -/
structure OperaAt : Prop where
  armoire : Locker.Armoire s.g r
  fresh {Q : (s.g.shape s.g.base).Center} (t : Locker.Request Q)
      (p : t.Package) (Y : Set (Root s.g)) :
    (t.salon p Y).Stock r → ∀ v,
    ∃ o : Ribbon s.P.out S, (t.salon p Y).pantry.Clear D r K s.P.t G₀ s.j v o
  staged (z : Visit s) : Staged D r s K (z.foyerAt G₀)
  skinny (z : Dolly s G₀) : Staged D r s K z.foyer
  later (z : Dolly s G₀) : ∃ j, z.Authorizes j ∧ z.i.tempo = j.tempo
  may (z : Dolly s G₀) {j} : (s.P.target Rush.Index).Fits ⊤ s.G s.P.face j →
    z.i.tempo ≤ j.tempo → z.Authorizes j

variable {D r s G₀ K} in
omit [Reamp] [W.Installed] [Payroll W] [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E] in
lemma OperaAt.quest (h : OperaAt D r s G₀ K) {ι : Type} [Fintype ι]
      {Q : (s.g.shape s.g.base).Center} (t : ι → Locker.Request Q)
      {v o} (pay : PaidAt D r s G₀ K t v o) (z : Visit s) :
    (z.foyerAt G₀).Quest o :=
  (h.staged z).quest t pay

abbrev WidthLawAt (z : Visit s) (k : Caliber s.g c) (mode : Seal.Mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  Poster D r s K (z.foyerAt G₀) mode (z.salaryAt G₀ k mode C α)
    (fun vol => z.invoiceAt G₀ k mode vol C α) C α

abbrev ProxyWidthLawAt (z : Dolly s G₀) {j} (h : z.Authorizes j)
    (k : Caliber s.g c) (mode : Seal.Mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  Poster D r s K z.foyer mode (z.salary h k mode C α)
    (fun vol => (z.H / vol) • z.salary h k mode C α) C α

abbrev RankLawAt (k : Caliber s.g c) (mode : Seal.Mode)
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) (w : J → ℝ) (i : s.P.SeatPad U)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  TokenLaw D r s G₀ K mode i (rankSalaryAt s G₀ k mode b w i C α) C α

abbrev ProxyLawAt (k : Caliber s.g c) (mode : Seal.Mode)
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) (w : J → ℝ) (i j : s.P.SeatPad U)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  TokenLaw D r s G₀ K mode i (rankProxySalaryAt s G₀ k mode b w i j C α) C α

/-- Center trace and auxiliary rank law at a unary palette. -/
structure RegimeAt : Prop extends OperaAt D r s G₀ K where
  width (z : Visit s) (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    WidthLawAt D r c s G₀ K z k mode C α
  rank (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}
      (far : b.Far w) (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    RankLawAt D r c s G₀ K k mode b w i C α
  widthProxy (z : Dolly s G₀) {j} (h : z.Authorizes j)
      (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    ProxyWidthLawAt D r c s G₀ K z h k mode C α
  proxy (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {w : J → ℝ} {i j : s.P.SeatPad U}
      (far : b.Far w) (fit : (s.P.patch I).Fits ⊤ G₀ s.P.face i)
      (broad : (s.P.patch I).Fits ⊤ s.G s.P.face j) (le : i.tempo ≤ j.tempo)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    ProxyLawAt D r c s G₀ K k mode b w i j C α

/-- Entry salaries agree at the ambient palette itself. -/
structure Straight : Prop where
  width (z : Visit s) (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    z.salaryAt s.G k mode C α = z.salary k mode C α
  rank (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}
      (far : b.Far w) (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    rankSalaryAt s s.G k mode b w i C α = rankSalary s k mode b w i C α

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
