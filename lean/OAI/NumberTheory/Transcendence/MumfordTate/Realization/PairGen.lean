module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameRule

/-!
# Systems of pairs as generators

See `PairGenProof`: these generate geometric systems, for natural rules.
We allow all degrees, pairs given by a closed immersion,
both schemes separated and of finite type.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.FrameRule

open Groups Cell

variable {K : IntermediateField ℚ ℂ} {I : Type*}

/-- Pair cohomology over K. -/
def PairGen (R : FrameRule K I) : RSys.Pred K I := fun {n} _ _ x =>
  ∃ (X Y : SchFT K) (f : Y ⟶ X) (i : ℤ) (r : (pair f).Frames (algebraMap K ℂ) i n),
    IsClosedImmersion f.hom ∧ R.obj r = x

end OAI.NumberTheory.Transcendence.MumfordTate.FrameRule
