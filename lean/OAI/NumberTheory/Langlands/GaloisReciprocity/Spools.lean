module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.Profile.Pull

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Returning from the primal tape to an emitter spindle

Interface for chamber readings (§73; also forward). Only uncolored slots
(zonal profiles), but all widths and primes. Cut notation like
`Gr.View`, without width zoom.
-/

open ArithmeticIntersections Arith Mixed OrderDual
open scoped Ac

variable {R : Arith} {K : Sky} {S : Static}

/-- Spindles on an emitter arithmetic for each passive alphabet, matched
with the primal tape carrying that coefficient. For windows `a b` are
always in emitter coordinates (thus `[−b,−a]` primal). -/
structure Spools (k : Seat R K) (b : MountOp S R) (E : Base) where
  spin : Alphabet → Spindle E.R
  dry (A : Alphabet) (w : ℝ) : k.Ecut (b.r.tile A) w → ((spin A).X w).Cut
  wet (A : Alphabet) (w : ℝ) (p : Nat.Primes) (u v : ℝ) :
    k.Acut (b.r.tile A) w p (-v) (-u) → Sb (E.P.reduce p u v ((spin A).X w).obj)
  lift (A : Alphabet) (v w : ℝ) :
    Mor (k.ET (b.r.tile A) w).obj (k.ET (b.r.tile A) v).obj →
    Mor ((spin A).X v).obj ((spin A).X w).obj

namespace Spools

variable {k : Seat R K} {b : MountOp S R} {E : Base} (Q : Spools k b E)

abbrev T (A : Alphabet) (w : ℝ) := (Q.spin A).X w

abbrev rad (A : Alphabet) (p : Nat.Primes) (v w : ℝ) :
    Mor (Q.T A w).obj (Q.T A v).obj :=
  (Q.spin A).rad w v (Finsupp.single p (w - v))

abbrev radG (A : Alphabet) (p : Nat.Primes) (v w : ℝ) :=
  (Q.T A w).map (Q.T A v) (Q.rad A p v w)

/-- Validity, including the window dictionary.

Weighed rank on windows (`rk`) agrees with length for normalized places
such as the prime places. -/
structure Valid : Prop where
  spindle (A) : (Q.spin A).Valid E.pal Set.univ 1
  dry_bij (A) {w} (hw : 0 ≤ w) : Function.Bijective (Q.dry A w)
  dry_le (A) {w} (hw : 0 ≤ w) (x y) : Q.dry A w x ≤ Q.dry A w y ↔ x ≤ y
  dry_rk (A) {w} (hw : 0 ≤ w) (x) : rk (Q.dry A w x) = rk x
  dry_ht (A) {w} (hw : 0 ≤ w) (x) :
    - (Q.T A w).d (Q.dry A w x) = k.ht (b.r.tile A) w x
  dry_slot (A) {w} (hw : 0 ≤ w) (f : Profile (⊥ : GField).G) :
    Q.dry A w (k.slot (b.r.tile A) w (f.pull 1)) = (Q.spin A).slot w ⊥ f
  wet_bij (A) {w} (hw : 0 ≤ w) (p u v) : Function.Bijective (Q.wet A w p u v)
  wet_le (A) {w} (hw : 0 ≤ w) (p u v x y) :
    Q.wet A w p u v x ≤ Q.wet A w p u v y ↔ x ≤ y
  wet_rk (A) {w} (hw : 0 ≤ w) (p u v x) : rk (Q.wet A w p u v x) = rk x
  wet_sp (A) {w} (hw : 0 ≤ w) (p u v x) :
    Q.wet A w p u v (k.sp (b.r.tile A) w p (-v) (-u) x) =
      E.P.sp p u v (Q.T A w) (Q.dry A w x)
  wet_slide (A) {w} (hw : 0 ≤ w) (p) {u v s t : ℝ} (hus : u ≤ s) (hvt : v ≤ t) (x) :
    Q.wet A w p s t (k.slide (b.r.tile A) w p (-v) (-u) (-t) (-s) x) =
      ((E.prime p).slide u v s t _).push (Q.wet A w p u v x)
  /-- Window translations correspond. -/
  wet_same (A) {w} (hw : 0 ≤ w) (p) {u v s t : ℝ} (h : width u v = width s t)
      (x : Sb (k.ET (b.r.tile A) w).obj) :
    ∃ y : Sb (Q.T A w).obj,
      Q.wet A w p u v (toDual ((k.P.reduce p (-v) (-u)).sub x)) = (E.P.reduce p u v).sub y ∧
      Q.wet A w p s t (toDual ((k.P.reduce p (-t) (-s)).sub x)) = (E.P.reduce p s t).sub y
  lift_id (A w) : Q.lift A w w (aid _) = aid _
  lift_seq (A u v w) (f : Mor (k.ET (b.r.tile A) v).obj (k.ET (b.r.tile A) u).obj) (g) :
    Q.lift A u w (g ≫ₐ f) = Q.lift A u v f ≫ₐ Q.lift A v w g
  lift_rad (A) {v w} (hv : 0 ≤ v) (h : v ≤ w) (p) :
    Q.lift A w v (k.radix (b.r.tile A) p v w) = Q.rad A p v w
  dry_lift (A v w g) (x : k.Ecut (b.r.tile A) v) :
    Q.dry A w (toDual (((k.ET (b.r.tile A) w).map (k.ET (b.r.tile A) v) g).pull x.ofDual)) =
      ((Q.T A v).map (Q.T A w) (Q.lift A v w g)).push (Q.dry A v x)
  wet_lift (A i j g p u v) (x : k.Acut (b.r.tile A) i p (-v) (-u)) :
    Q.wet A j p u v (toDual (((k.P.reduce p (-v) (-u)).map g).pull x.ofDual)) =
      ((E.P.reduce p u v).map (Q.lift A i j g)).push (Q.wet A i p u v x)

namespace Valid

variable {Q : Spools k b E} (hQ : Q.Valid)

include hQ in
theorem dry_rad (A) {v w} (hv : 0 ≤ v) (h : v ≤ w) (p x) :
    Q.dry A v (k.rad (b.r.tile A) p v w x) = (Q.radG A p v w).push (Q.dry A w x) := by
  let X := b.r.tile A
  have e : k.radixG X p v w =
      (k.ET X v).map (k.ET X w) (k.radix X p v w) := by
    simpa only [Bundle.map_aid] using!
      (Bundle.map_tensor (k.t.T v) X (k.t.T w) X (k.t.radT p v w) (aid _)).symm
  rw [Seat.rad, e, hQ.dry_lift, hQ.lift_rad A hv h]

include hQ in
theorem wet_rad (A) {w' w} (hw' : 0 ≤ w') (h : w' ≤ w) (q p u v x) :
    Q.wet A w' p u v (k.radWin (b.r.tile A) q w' w p (-v) (-u) x) =
      ((E.P.reduce p u v).map (Q.rad A q w' w)).push (Q.wet A w p u v x) := by
  rw [Seat.radWin, hQ.wet_lift, hQ.lift_rad A hw' h]

def liftIso (A v w) (g : IsoA (k.ET (b.r.tile A) w).obj (k.ET (b.r.tile A) v).obj) :
    IsoA (Q.T A v).obj (Q.T A w).obj where
  hom := Q.lift A v w g.hom
  inv := Q.lift A w v g.inv
  hom_inv := by rw [← hQ.lift_seq, g.inv_hom, hQ.lift_id]
  inv_hom := by rw [← hQ.lift_seq, g.hom_inv, hQ.lift_id]

/-- Act contravariantly by any passive-register isomorphism. -/
def turn (A w) (g : IsoA (b.r.tile A).obj (b.r.tile A).obj) :
    IsoA (Q.T A w).obj (Q.T A w).obj :=
  hQ.liftIso A w w ((IsoA.refl _).tensor g)

theorem turn_hom (A w g) :
    (hQ.turn A w g).hom = Q.lift A w w ((k.t.T w).obj ◁ₐ g.hom) := rfl

theorem turn_rad (A) {v w} (hv : 0 ≤ v) (h : v ≤ w) (p g) :
    (hQ.turn A w g).hom ≫ₐ Q.rad A p v w =
      Q.rad A p v w ≫ₐ (hQ.turn A v g).hom := by
  rw [← hQ.lift_rad A hv h, turn_hom, turn_hom, ← hQ.lift_seq, ← hQ.lift_seq,
    Seat.radix, wr_seq_wl, wl_seq_wr]

theorem dry_turn (A w) (g : IsoA (b.r.tile A).obj (b.r.tile A).obj)
    (x : k.Ecut (b.r.tile A) w) :
    Q.dry A w (toDual (((k.t.T w).gen ◁ₐ
      ((b.r.tile A).map (b.r.tile A) g.hom)).pull x.ofDual)) =
      ((Q.T A w).map (Q.T A w) (hQ.turn A w g).hom).push (Q.dry A w x) := by
  rw [turn_hom, ← hQ.dry_lift]
  have e := Bundle.map_tensor (k.t.T w) (b.r.tile A) (k.t.T w) (b.r.tile A)
    (aid _) g.hom
  rw [Bundle.map_aid] at e
  rw [← e]

end Valid
end Spools
end OAI.NumberTheory.Langlands.GaloisReciprocity
