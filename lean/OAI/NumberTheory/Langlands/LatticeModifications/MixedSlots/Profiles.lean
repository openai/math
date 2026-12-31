module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Profit

/-!
# Flat prefix check on mixed rectangles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open ArithmeticIntersections Arith Duration

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R)

/-- Also allow poses without anchoring. -/
abbrev Trial.Allows (a : Trial w) (n : ℕ) (i : a.I) (x : a.Pose i) :=
  ∀ b, (a.r b).Allows (w.badges b) n i (x b)

/-- Uniform evaluated displacement profile. Includes the mass at the top.
Even the strict tail at width W. -/
def Trial.Profile (a : Trial w) (t : w.Tree) (τ : a.Times) :=
  ∀ δ, 0 < δ → δ ≤ 1 → ∀ n, ∀ᶠ i in a.U.f, ∀ x, a.Allows n i x → ∀ e,
    let z := (B.prime p).sections.rep (a.rect f t τ i x) e
    z ≤ 0 ∧
    (1 - δ/2) * a.mass i ≤ face z 0 ∧
    ceil z 0 (a.W i) ≤ (1 + δ/2) * a.mass i

def Profiles (w : Piece l) (f : Festival B T R) :=
  ∀ (a : Trial w) (t : w.Tree) (τ : a.Times), a.Lengthy τ → a.Profile f t τ

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
