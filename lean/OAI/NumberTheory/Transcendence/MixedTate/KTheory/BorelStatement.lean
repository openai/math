module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableTelescope
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Rank statement for the GL telescope

This is the Borel-type input to the computation of rational motivic cohomology.
It is a version for the GL telescope, for number fields with no real places.
The surjectivity hypothesis will follow from localization.
-/

@[expose] public section
noncomputable section

open CategoryTheory NumberField

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

def BorelBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (m : ℕ), 2 ≤ m →
    Function.Surjective
      ((TelGL.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))).H (-(m:ℤ))) →
      let V := (TelGL.obj (.of K)).H (-(m:ℤ))
      Module.Finite ℚ V ∧
      Module.finrank ℚ V ≤ if Even m then 0 else Fintype.card (InfinitePlace K)

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable
