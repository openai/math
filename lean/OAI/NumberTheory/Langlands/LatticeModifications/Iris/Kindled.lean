module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor

/-!
# Kindled pulse

A variant of `Flammable` with all words positive, and input word
chosen independently of the outer year. Use raw receipt of endpoint
coupons.

The guard condition is to be used to pass from this criterion to
the `Flammable` one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open PIT Supply Peak Filter
open scoped Topology

variable {I : Type} {M : Machine I} {L : Lamps M} {R : Turret}

abbrev tag (s : Station I) (m : I → Marker) : Ticket I :=
  ⟨s.U, s.unit m, fun _ => Scale.unit_pos ..⟩

/-- Row scaling. -/
def Reel.Rated {J : Type} {B : I → Tokens} (r : Reel M J B)
    (U : UFrame I) (rate : I → ℝ) : Prop :=
  RankOne M U r.D ∧ ∀ᶠ i in U.f, (M.bench i).rank (r.E i) = (rate i)⁻¹

abbrev Stream (M : Machine I) (R : Turret) (B : I → Tokens) :=
  ∀ t : R.T, Reel M (R.M t) B

/-- Frames at raw target word. -/
abbrev raw (P : Chromatic L R) (t : R.T) (X : I → Tokens) :
    Frames L (R.M t) X :=
  fun i j b => (P t j b).cut i (X i)

variable (s : Station I) (S T : Finset ℕ) (H : Qty) (P : Chromatic L R)
variable (x y : Qty) (mass : ℝ)

def AtSpeed (q : Call I) (r : Stream M R (q.extra S T)) : Prop :=
  ∀ᶠ t in R.U.f, (r t).Rated s.U (fun i => mass * s.unit (Slots.markers q.m T) i)

/-- The positive-word criterion. -/
def Kindled : Prop :=
  ∀ q : Call I, q.AmberCall s S T x y →
    ∃ r : Stream M R (q.extra S T), AtSpeed s S T mass q r ∧
      ∀ b : ℚ, 0 < b → ∀ A,
        Amber (s.onSlots S) (b • H) A (Slots.markers q.m S) →
        (∀ᶠ i in s.U.f, Disjoint (A i) (q.delta S i)) →
        Tendsto (fun t => (tag s (Slots.markers q.m S)).score L
          ((r t).movie A (raw P t (fun i => A i ∪ q.extra S T i))))
          R.U.f (𝓝 0)

/-- Protection of the readouts and other standing assumptions. -/
structure Guard (B : Kite.Provider M) : Prop where
  pos : 0 < mass
  splits : Bisects s S T
  white (b : ℚ) : 0 < b → (s.onSlots S).F.White (b • H)
  source : ∃ C, Anchor (s.onSlots S) L C
  joint : Anchor s L B
  target (b : ℚ) : 0 < b →
    ∀ᶠ t in R.U.f, ∀ j c, Protected s B (b • H + x + y) (P t j c)

class KindledKit : Prop where
  flammable {I : Type} {M : Machine I} {L : Lamps M} {R : Turret}
    {s : Station I} {S T : Finset ℕ} {H : Qty} {P : Chromatic L R} {x y : Qty}
    {mass : ℝ} {B : Kite.Provider M} :
    Guard s S T H P x y mass B →
    Kindled s S T H P x y mass →
    Flammable s S T H P x y mass

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
