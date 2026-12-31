module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program.Gavel
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Longer
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant

/-!
# Claiming upper pressure at the station

`Drum`: at each bank and any suitable crown,
claim upper bounds, domain-change stability, countability and compatibility
with ordinary wage. This law does not include saturation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Filter Program

variable [GenericKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

/-- Upper estimates for a recession program, with constant-price
cost compatible with the shelf layer. -/
structure Beat {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {f : Fleet R p}
    (j : Program f U l y)
    {R₀ : Wall.Roster} {Q : Wall.Shape R₀} {O : Wall.Layer Q}
    {M : Wall.Farm O} (w : Ward M j.sky) : Prop where
  valid : j.Valid
  gavel : Gavel valid w
  weak : w.L ∈ M.special.gd.weak
  price : w.σ * w.C.gross w.L = j.r.s0.wage j.r.x j.P j.A
  collapse (d i) :
    w.tab (sheet valid i).surface j.home d =
      w.tab (sheet valid i).surface (j.r.Home U j.A) d

def Drum (b : Bank) (f : Fleet R p) (l : S.Scope p) (c : Census) : Prop :=
  ∀ [Nonempty f.Single]
    {I : Type} {U : UFrame I} [U.CI]
    {y : ℕ → S.QuakeShape}
    (r : Station I l y) {a} {v : Viewport U}
    (_ : r.Valid U a) (_ : ∀ i, v.width i = 1)
    {B : Type} [Fintype B] [DecidableEq B]
    {g : Rise l B} (G : g.Guard y a.slots)
    {D : Diadem g} {k : Crown D},
    c.accept k → D.Fits (G.tags r.v0) →
    ∀ (X : D.Rig) (hx : k.on X) (hv : G.view.Views a.slots),
      Beat (b.program r a U f v) (k.ward X hx G r U a ⊤ hv)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
