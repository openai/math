module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.BasicCover

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


variable {k : Type} [CommRing k]
variable {R S T : Aff k}

/-- Spectrum of an affine. -/
abbrev Aff.space (S : Aff k) := PrimeSpectrum S.unop

/-- Map of spectra. -/
def spaceMap (f : S ⟶ T) : C(S.space, T.space) :=
  ⟨PrimeSpectrum.comap (coeff f), PrimeSpectrum.continuous_comap _⟩

@[simp] theorem spaceMap_id (S : Aff k) : spaceMap (𝟙 S) = .id _ := by
  ext
  rfl

@[simp] theorem spaceMap_comp (f : R ⟶ S) (g : S ⟶ T) :
    spaceMap (f ≫ g) = (spaceMap g).comp (spaceMap f) := by
  ext
  rfl

/-- Open subsets of an affine. -/
abbrev affOpen (S : Aff k) := TopologicalSpace.Opens S.space

/-- Pullback of an open. -/
abbrev preimage (f : S ⟶ T) (V : affOpen T) : affOpen S :=
  TopologicalSpace.Opens.comap (spaceMap f) V

@[simp] theorem mem_preimage (f : S ⟶ T) (V : affOpen T) (x : S.space) :
    x ∈ preimage f V ↔ spaceMap f x ∈ V := .rfl

@[simp] theorem preimage_id (V : affOpen S) : preimage (𝟙 S) V = V := by
  ext
  simp

@[simp] theorem preimage_comp (f : R ⟶ S) (g : S ⟶ T) (V : affOpen T) :
    preimage (f ≫ g) V = preimage f (preimage g V) := by
  ext
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
