module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Drill
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesRadio
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Audition.Bundle

/-!
# Ramp budget and radio
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign Trial Sampling _root_.Topology
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {s : w.Face} {a : Trial w}

/-- Tests can be chosen for each pole, at any price, countably many
and uniform across the scalar auditions. -/
structure Antenna (a : Trial w) where
  tests (M : Ramp a) {s : w.Face} (c : w.Claim s) (R : ℝ) (hR : 0 < R) (h : ℝ) :
    Set (Set a.Point)
  count (M) {s} (c : w.Claim s) (R hR h) : (tests M c R hR h).Countable
  sub (M) {s} (c : w.Claim s) (R hR h) : ∀ t ∈ tests M c R hR h, t ⊆ M.zone c R

def Piece.factor (w : Piece l) (s : w.Face) := w.sigma / (w.shape s).dim.factorial

lemma Piece.factor_pos (w : Piece l) (s : w.Face) : 0 < w.factor s :=
  div_pos w.sigma_pos (by positivity)

variable {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

structure Stock (τ : Antenna a) (B : OrderSheet a.U a.Pose A) : Prop where
  bank (M : Ramp a) {s} (T : w.Sampler s) :
    (M.wharf s B.surface).Bankable (pier T) Poster.area (w.shape s).dim (w.factor s)
  radio (M : Ramp a) {s} (c : w.Claim s) (R hR h) :
    B.Broadcasts (M.zone c R) h (τ.tests M c R hR h)

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

namespace Audition

variable [Serre.Available.{0}]

abbrev sale (x : Audition a f) (hx : x.Tuneful) :=
  x.capsule.book hx.valid a.viewport

abbrev book (x : Audition a f) (hx : x.Tuneful) := (x.sale hx).book

end Audition


/-- Activation and pole budget on all compatible scalar books, with a
common radio apparatus for the whole trial. -/
structure Powered [Serre.Available.{0}] (a : Trial w) (f : Fleet R p) : Prop where
  ramp : Nonempty (Ramp a)
  supply : ∃ τ : Antenna a, ∀ x : Audition a f,
    ∃ t : x.Tuneful, Stock τ (x.book t) ∧ Hot (x.book t).surface

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
