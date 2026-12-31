module

public import OAI.NumberTheory.Langlands.Gal
public import OAI.NumberTheory.Langlands.OpenSubgroup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  (S : OpenSubgroup (AbsGal ℚ))

/-- Open subgroup of the compact group cut out by a Galois mask. -/
def galMask : OpenSubgroup K :=
  OpenSubgroup.comap (GalCompact.gal K).toMonoidHom (GalCompact.gal K).continuous S

lemma mem_galMask (k : K) : k ∈ galMask K S ↔ GalCompact.gal K k ∈ S := Iff.rfl

namespace galMask

open Langlands

/-- Galois projection onto the mask. -/
def gal : galMask K S →ₜ* S :=
  ((GalCompact.gal K).comp (galMask K S).subtypeₜ).codRestrict S (fun k => k.property)

@[simp]
lemma gal_coe (k : galMask K S) :
    (gal K S k : AbsGal ℚ) = GalCompact.gal K k := rfl

lemma gal_surjective : Function.Surjective (gal K S) := by
  rintro ⟨g, hg⟩
  obtain ⟨k, rfl⟩ := GalCompact.gal_surjective K g
  exact ⟨⟨k, hg⟩, rfl⟩

lemma index : (galMask K S).toSubgroup.index = S.toSubgroup.index :=
  S.toSubgroup.index_comap_of_surjective (GalCompact.gal_surjective K)

end OAI.NumberTheory.Langlands.galMask
