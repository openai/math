module

public import OAI.NumberTheory.Langlands.MGL.Characters
public import OAI.NumberTheory.Langlands.HaarBase
import OAI.NumberTheory.Langlands.ModularCharacter

/-!
# Unimodularity of GL

It follows from identification of characters on scalars, since the modular character
is trivial on the center.
-/

public section

open MeasureTheory MeasureTheory.Measure

namespace OAI.NumberTheory.Langlands

lemma modularCharacter_of_central {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (x : G)
    (h : ∀ y, x * y = y * x) : modularCharacter x = 1 := by
  borelize G
  apply modularCharacter_eq_of_map haar
  rw [show (· * x) = (x * ·) from funext fun y ↦ (h y).symm, map_mul_left_eq_self, one_smul]

namespace MGL

instance {n : ℕ} {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [LocallyCompactSpace (MGL n R)] [CharactersDetermined R] :
    Unimodular (MGL n R) where
  mod_eq_one :=
    CharactersDetermined.eq_of_scalar modularCharacter 1
      continuous_modularCharacter continuous_const
      (fun _ ↦ modularCharacter_of_central _ (Matrix.GeneralLinearGroup.scalar_commute _))

end MGL
end OAI.NumberTheory.Langlands
