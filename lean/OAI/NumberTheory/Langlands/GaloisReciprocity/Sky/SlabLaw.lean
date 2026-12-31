module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shot
public import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Scalar contact estimate needed for flip

For a good prime-power displacement and scalar slabs (all group tags)
in a pair of thin matched intervals, the cross term of the height
equals the prime contact up to a quadratic error (archimedean density).
This property is an input to the lens flip theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Sky

/-- Scalar height intercept (on regular profiles). -/
def slotIntercept (K : Sky) (F : Profile K.G) : ℝ :=
  (K.energy F).toReal - F.mass * F.moment

structure SlabLaw (K : Sky) : Prop where
  regular (a b c : ℝ) : K.Regular (Profile.slab a b c)
  mix (p : Nat.Primes) (hp : K.good p) (j : ℕ) (hj : 0 < j) (a b c : ℝ) (hc : 0 < c) :
    ∃ C ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ l r : ℝ, a ≤ l → l < r → r ≤ b → r - l ≤ δ →
      let τ := j * Real.log p.val
      let F : Profile K.G := Profile.slab l r c
      let G : Profile K.G := Profile.slab (l+τ) (r+τ) c
      K.slotIntercept F + K.slotIntercept G - K.slotIntercept (F+G) ≤
        K.contact p j F G + C * (r-l)^2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Sky
