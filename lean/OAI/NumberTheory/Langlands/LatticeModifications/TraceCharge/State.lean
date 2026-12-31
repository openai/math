module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin

/-! # State variables in the center trace calculation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Wall AG _root_.MeasureTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (g : Rise l Unit)

abbrev mid (S : FieldSetup F) := S.clock.totalDim / 2
abbrev plan := (g.shape g.base).profile ()
abbrev Powers := (plan g).Aux → ℕ

/-- State coordinates include arbitrary auxiliary hyperplane powers;
powers above the dimension on some axis are ignored. -/
abbrev State [BM (Space (l.roster Unit).k)] (C : Canvas (l.setting Unit)) :=
  Powers g → MarkCH C.rep (plan g).word

/-- The actual plaque integral. The frame is at the fan's front; we use
this on functions constant on frame fibers. -/
def total (l : S.Scope p) (v : S.FanMap) (u : (Canvas.full (l.setting Unit)).space) : ℂ :=
  ∫ d in v.panel l, u.val d ∂(Plaque.Geo.μ (l.geometry.pi Unit))

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

