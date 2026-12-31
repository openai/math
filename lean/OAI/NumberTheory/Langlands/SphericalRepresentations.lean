module

public import OAI.NumberTheory.Langlands.BZ.Segment
public import OAI.NumberTheory.Langlands.LocalChar.Unramified
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
import OAI.NumberTheory.Langlands.SmRep.Fixed

/-!
# Spherical smooth representations; unramified letters
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MGL

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

namespace SmRep

/-- Spherical smooth representation. -/
def Spherical (π : SmRep (MGL n K)) : Prop :=
  π.fixed (maxK n K) ≠ ⊥

lemma Spherical.of_injective {π σ : SmRep (MGL n K)} (h : π.Spherical)
    (f : π.Hom σ) (hf : Function.Injective f) : σ.Spherical := by
  obtain ⟨v,hv,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact (Submodule.ne_bot_iff _).mpr ⟨f v,f.mem_fixed hv,(map_ne_zero_iff f hf).mpr h0⟩

lemma IsIso.spherical_iff {π σ : SmRep (MGL n K)} (e : π.IsIso σ) :
    π.Spherical ↔ σ.Spherical := by
  obtain ⟨e⟩ := e
  exact ⟨fun h => h.of_injective e.toHom e.injective,
    fun h => h.of_injective e.symm.toHom e.symm.injective⟩

end SmRep

namespace BZ

/-- Spherical irreducible. -/
def Irr.Spherical (x : Irr K) : Prop :=
  x.rep.Spherical

lemma Irr.spherical_ofRep {π : SmRep (MGL n K)} (h : π.Irred) :
    (ofRep π).Spherical ↔ π.Spherical :=
  (isIso_ofRep h).spherical_iff

variable [LocalFld K] [IsUltrametricDist K]

/-- An unramified letter: rank one with unramified central character. -/
def Letter.Unramified (l : Letter K) : Prop :=
  l.rank = 1 ∧ l.toIrr.central.Unramified

end BZ

end OAI.NumberTheory.Langlands
