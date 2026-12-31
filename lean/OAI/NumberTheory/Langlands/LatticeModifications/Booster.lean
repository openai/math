module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesSpeaker

/-!
# Spectator powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac

universe u
variable {I : Type u} {U : UFrame I}

structure Booster (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] where
  bundle : ∀ i, FB (C i)
  pos (i) : 0 < len (C i) (win 1 (bundle i))

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)]

abbrev Booster.rank (E : Booster C) (i) := len (C i) (win 1 (E.bundle i))

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

/-- Spectators factor isomorphically. -/
structure Booster.Feeds (E F G : Booster C) where
  feed (i) : IsoA (G.bundle i) (E.bundle i ⊗ₒ F.bundle i)

namespace Aerial

variable (X : Aerial C) (E : Booster C) (v : Viewport U)

def boost : Aerial C where
  bundle i := X.bundle i ⊗ₒ E.bundle i
  unit i := X.unit i * E.rank i
  unit_pos i := mul_pos (X.unit_pos i) (E.pos i)

lemma sound_scale (i) :
    ((X.boost E).sound v).scale i = (X.sound v).scale i * E.rank i :=
  (mul_assoc ..).symm

end Aerial

end OAI.NumberTheory.Langlands.LatticeModifications
