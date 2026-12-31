module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Caption
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Program

/-!
# Primetime ABI

`Screenplay P p` asks for Era program `P` locally previewed by
program plans `p` at each phase. Contains all the trajectory, agreement
and price-continuity requirements as inputs. No sweep hypotheses, no
Era SPOT required.

`AirAPI` asserts exact earnings terms (Program.OnAir).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter Cuisine Cube Sleeve
open scoped Ac Topology

section
variable {C : Calendar} (u : Promoter C.viewer) (v : ∀ e, Promoter (C.v e))

/-- Era unary assembly inputs at a given turn. -/
structure Signal (w : Qty) (r : ℚ) : Prop where
  nonneg : 0 ≤ w
  same : u.s.U = C.U
  station : ∀ᶠ j : C.Row in C.frame.f, C.byRow.station u.s j = (v j.1).s
  promo : ∀ᶠ e in C.V.f, (v e).d ≤ u.d ∧ (v e).turn w r

  adjusted : u.s.Adjusted
  bare : r = 0 →
    (bareOffice u.s.F C.viewer).duo.Rates u.s (bareHead u.s.F) ∧
    (bareOffice u.s.F C.viewer).duo.Peer u.s (bareHead u.s.F)
  lit : u.lights →
    (along u.s.F u.aperture u.torches).Rates u.s u.head ∧
    (along u.s.F u.aperture u.torches).Peer u.s u.head
  towers : u.lights → ∀ᶠ e in C.V.f,
    (v e).lights ∧
    (v e).narrow.Peer (Course.station (C.J e) (v e).s) (v e).head ∧
    C.byEpoch.station u.s e = Course.station (C.J e) (v e).s ∧
    u.aperture = (v e).aperture ∧
    C.byEpoch.duplex (along u.s.F u.aperture u.torches) e = (v e).narrow

end
section

variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
  {C : Calendar} {T : C.Track}
  (P : Program T.era C.viewer Z)
  (p : ∀ e, Sleeve.Plan (T.row e) (C.v e) Z)

abbrev rowRecipe (j : C.Row) := (p j.1).recipe j.2

def Scheduled (a : Bool) (x : Qty) (u : ℚ) (A : Batch C.machine.N) :=
  P.lease a x u ∧ ∃ D m E c, Slot (M := C.machine) T.era D m x E c ∧ A = .word D E

structure Screenplay : Prop where
  pad : 0 ≤ T.pad
  preview : ∀ᶠ e in C.V.f, Preview (p e) (C.J e)

  signal {b w r} : (P.side b).turn w r →
    Signal (P.side b) (fun e => (p e).side b) w r

  lease {a x u} : P.lease a x u → ∀ᶠ e in C.V.f, (p e).lease a x u
  invoice {a x u} : P.lease a x u → ∀ z,
    Tendsto (fun e => (p e).xi a x u z) C.V.f (𝓝 (P.xi a x u z))
  cross {a x u u' z} : P.lease a x u → P.lease (!a) x u' → P.cross a x u u' z →
    ∀ᶠ e in C.V.f, (p e).cross a x u u' z
  allow {a x u u' z δ} : P.lease a x u → P.lease (!a) x u' → P.allow a x u u' z δ →
    ∀ᶠ e in C.V.f, (p e).allow a x u u' z δ

  caption {a x u A} : Scheduled P a x u A →
    Caption C.replay P.recipe (rowRecipe p) x A
  ep {a x u A} : Scheduled P a x u A →
    Tide.Settles (fun i => (C.viewer.lamp i).H) C.replay (glow C.viewer.lamp A)
      (P.epic a x u A)
      (fun j => (p j.1).epic a x u (snippet C.replay A j))
  edges {a x u A x' u' A'} : Scheduled P a x u A → Scheduled P a x' u' A' → x ≤ x' →
    ∀ f : Tape C.machine A A', ∀ᶠ j in C.frame.f, ∀ z,
      (mealMap (C.W j.1) (C.v j.1).lamp (snipTape C.replay f j)).push
          ((rowRecipe p j).k x (snippet C.replay A j) z) ≤
        (rowRecipe p j).k x' (snippet C.replay A' j) z

end

class AirAPI : Prop where
  onAir [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
    {C : Calendar} {T : C.Track} [C.U.CI]
    {P : Program T.era C.viewer Z}
    {p : ∀ e, Sleeve.Plan (T.row e) (C.v e) Z} :
    Screenplay P p → P.OnAir

export AirAPI (onAir)

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
