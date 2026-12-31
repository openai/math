module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Accord

/-!
# Basic laws for seating at a wage

Limit-width poses, used on `Swell` batches. Here no comparison between
different markings via windlasses is presumed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage

open PIT Supply
open scoped Ac

variable {I : Type} {M : Machine I} [Serre.Available.{0}] {p : Lamps M}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- Elementary wage laws. -/
structure Seats (s : Station I) (w : Wage s.U p Z) : Prop where
  worth : ∃ vol, Worthy s p vol
  white {x b} : w.pose x b → s.F.White x
  nonneg {x b} : w.pose x b → 0 ≤ b
  below {x b b'} : w.pose x b → 0 ≤ b' → b' ≤ b → w.pose x b'
  full {x b a y m c} : w.pose x b → Swell M s x a y m c → w.Full x a
  sends {x b a y m c x' b' a' y' m' c'} :
    w.pose x b → Swell M s x a y m c → w.pose x' b' → Swell M s x' a' y' m' c' →
    x ≤ x' → (∀ᶠ i in s.U.f, y i ≤ y' i) → ∀ (f : Tape M a a') (z),
      (mealMap s.U p f).push (w.recipe.k x a z) ≤ w.recipe.k x' a' z
  openCut {x b a y m c} : w.pose x b → Swell M s x a y m c → w.cut x 0 a = ⊤
  anti {x b b' a y m c} :
    w.pose x b → Swell M s x a y m c → 0 ≤ b' → b' ≤ b → w.cut x b a ≤ w.cut x b' a
  moves {x b a y m c a' y' m' c'} :
    w.pose x b → Swell M s x a y m c → Swell M s x a' y' m' c' →
    (∀ᶠ i in s.U.f, y i ≤ y' i) → ∀ f : Tape M a a',
      (mealMap s.U p f).push (w.cut x b a) ≤ w.cut x b a'

/-- Wage invoice. -/
def Charges (s : Station I) (w : Wage s.U p Z) (fee : Qty → ℚ → Z → ℝ) :=
  ∀ {x b a y m c}, w.pose x b → Swell M s x a y m c → ∀ z,
    rk (w.share z x b a) = c * fee x b z

/-- Uniform share length by pose and mass. -/
def Uniform (s : Station I) (w : Wage s.U p Z) :=
  ∀ {x b a y m c a' y' m'}, w.pose x b → Swell M s x a y m c →
    Swell M s x a' y' m' c → ∀ z, rk (w.share z x b a) = rk (w.share z x b a')

variable {s : Station I} {w : Wage s.U p Z} {fee : Qty → ℚ → Z → ℝ}
variable {x : Qty} {b : ℚ} {a a' : Batch M.N} {y y' : I → Qty}
variable {m m' : I → Marker} {c c' : ℝ}

lemma Charges.uniform (h : Charges s w fee) : Uniform s w :=
  fun p a b z => (h p a z).trans (h p b z).symm

variable (h : Seats s w)
include h
lemma Seats.fits (ha : Swell M s x a y m c) : (plank s.U p).ok (glow p a) :=
  h.worth.choose_spec.fits ha

lemma Seats.zero (p : w.pose x b) : w.pose x 0 :=
  h.below p le_rfl (h.nonneg p)

lemma Seats.same (pose : w.pose x b) (ha : Swell M s x a y m c)
    (ha' : Swell M s x a' y' m' c') (le : ∀ᶠ i in s.U.f, y i ≤ y' i)
    (f : Tape M a a') : w.Paid x b x b f :=
  ⟨h.sends pose ha pose ha' le_rfl le f, h.moves pose ha ha' le f⟩

variable [s.U.CI]

lemma Seats.share_zero (pose : w.pose x b) (ha : Swell M s x a y m c) (z) :
    w.share z x 0 a = ⊤ := by
  rw [share_eq, h.openCut pose ha]
  exact ((h.full pose ha).choose_spec z).spread_top

lemma Seats.share_le (pose : w.pose x b) (ha : Swell M s x a y m c)
    {b'} (nn : 0 ≤ b') (le : b' ≤ b) (z) :
    w.share z x b a ≤ w.share z x b' a := by
  rw [share_eq, share_eq]
  exact mono_spread (h.anti pose ha nn le)

lemma Charges.earnings (d : Charges s w fee) (pose : w.pose x b)
    (ha : Swell M s x a y m c) (z) :
    len _ (w.earns z x b a) = c * fee x b z :=
  ((h.full pose ha).earned_length z b).trans (d pose ha z)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage
