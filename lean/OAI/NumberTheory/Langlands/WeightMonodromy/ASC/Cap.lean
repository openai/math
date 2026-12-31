module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Plate

/-!
# Slab bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

/-- Coarse fee bound for a wound packet or keep tag. -/
def Plate.cap (b : Plate) (C B τ R κ : ℝ) : ℝ :=
  C * R * (B / κ)^4 * b.a * (b.U * b.a + τ)

/-- Regularity and energy need only an upper bound on plain slabs;
we impose no quantitative bound for individual columns. -/
structure SkyBound (K : Sky) (C : ℝ) : Prop where
  regular (s : Side) (b : Plate) : (b.X K s).Regular
  col (s : Side) (b : Plate) (g : K.G) : (b.col s g).Regular
  energy (s : Side) (b : Plate) (ok : b.OK) :
    (b.X K s).energy ≤ C * (b.U * b.a^2)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
