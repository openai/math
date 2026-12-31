module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beamlet

/-! # Tracks for bands -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}


/-- A beamlet running east from `(x,a)` in direction `(v,b)`.
Includes stencil data to make price assertions convenient. -/
structure Track (O : Objective (f.years I) U F m) (d : ℕ) (x : Qty) (a : O.D)
    (v : Qty) (b : O.D) extends Beamlet O d where
  width (q) : toBeamlet.w q = x + q • v
  yaw (q) : toBeamlet.fee q = a + q • b
  origin : toBeamlet.s.origin = O.head.label x a
  dir : toBeamlet.s.dir () = O.head.label v b

structure Routes (O : Objective (f.years I) U F m) (d : ℕ) : Prop where
  scale {x a} : O.head.live x a → ∀ q : ℚ, 0 < q → O.head.live (q • x) (q • a)
  head : O.head.Valid F
  tracks {x a v b} : F.supports x → O.head.live v b → Nonempty (Track O d x a v b)


variable {x v : Qty} {a b : O.D} {d : ℕ}
variable (r : Track O d x a v b)

theorem Track.safe (u : Routes O d) {s : O.Scope} (h : s.Open)
    (hx : s.Allows x a) (hv : O.head.live v b) : r.Safe s := by
  intro q hq
  rw [r.width,r.yaw]
  rcases hq.eq_or_lt with hq | hq
  · simpa only [← hq, zero_smul, add_zero] using hx
  · have h' := u.scale hv q hq
    exact ⟨u.head.live_add hx.live h',h.add hx h'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
