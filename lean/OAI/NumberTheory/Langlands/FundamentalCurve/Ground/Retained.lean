module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.GroupTheory.GroupAction.Defs

/-! # Enumerating the retained loci -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground
open TopologicalSpace

/-- A numbering of the compact place orbits, with no repetitions. -/
structure Retained (G : Ground) where
  slot : ℕ → Compacts G.Pt
  open_slot (i) : IsOpen (slot i : Set G.Pt)
  orbit (i) : ∃ χ, (slot i : Set G.Pt) = MulAction.orbit G.Z χ
  cover (χ : G.Pt) : ∃ i, χ ∈ slot i
  inj : Function.Injective slot

namespace Retained
variable {G : Ground} (o : G.Retained) {i j : ℕ} {χ : G.Pt}

lemma nonempty (i) : (o.slot i : Set G.Pt).Nonempty := by
  obtain ⟨χ,e⟩ := o.orbit i
  rw [e]
  exact ⟨_, MulAction.mem_orbit_self χ⟩

lemma eq_orbit (h : χ ∈ o.slot i) : (o.slot i : Set G.Pt) = MulAction.orbit G.Z χ := by
  obtain ⟨y,e⟩ := o.orbit i
  change χ ∈ (o.slot i : Set G.Pt) at h
  rw [e] at h ⊢
  exact (MulAction.orbit_eq_iff.mpr h).symm

lemma smul_mem (h : χ ∈ o.slot i) (z : G.Z) : z • χ ∈ o.slot i := by
  change _ ∈ (o.slot i : Set G.Pt)
  rw [o.eq_orbit h]
  exact ⟨_,rfl⟩

lemma smul_mem_iff (z : G.Z) : z • χ ∈ o.slot i ↔ χ ∈ o.slot i :=
  ⟨fun h => inv_smul_smul z χ ▸ o.smul_mem h z⁻¹, fun h => o.smul_mem h z⟩

lemma unique (h : χ ∈ o.slot i) (h' : χ ∈ o.slot j) : i = j :=
  o.inj (SetLike.coe_injective ((o.eq_orbit h).trans (o.eq_orbit h').symm))

lemma disjoint (h : i ≠ j) :
    Disjoint (o.slot i : Set G.Pt) (o.slot j : Set G.Pt) :=
  Set.disjoint_left.mpr fun _ ha hb => h (o.unique ha hb)

lemma contains (o' : G.Retained) (i) : ∃ j, o'.slot j = o.slot i := by
  obtain ⟨χ,h⟩ := o.nonempty i
  obtain ⟨j,h'⟩ := o'.cover χ
  exact ⟨j, SetLike.coe_injective ((o'.eq_orbit h').trans (o.eq_orbit h).symm)⟩

lemma embedding (o' : G.Retained) : ∃ e : ℕ ↪ ℕ, ∀ i, o'.slot (e i) = o.slot i := by
  choose f hf using o.contains o'
  exact ⟨⟨f,fun i j h => o.inj (by rw [← hf i, ← hf j,h])⟩, hf⟩

end Retained
end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
