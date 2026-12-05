module

public import OAI.Yamabe.Cohomology.CompactSupports
public import OAI.Yamabe.Cohomology.CoverInduction

namespace OAI

/-!
# Compact Alexander–Spanier cochains as a cosheaf
-/

public section
noncomputable section

open Set TopologicalSpace
namespace Yamabe.Cohomology.AlexanderSpanier.Ac

variable {X : Type*} [TopologicalSpace X] [NormalSpace X]

theorem within_union {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) :
    within (s ∪ t) = within s ⊔ within t := by
  refine le_antisymm ?_ (sup_le (mono subset_union_left) (mono subset_union_right))
  intro a ha
  have h : supp a \ t ⊆ s := fun _ hx => (ha.2 hx.1).resolve_right hx.2
  obtain ⟨U,hU,hsub,hcl⟩ := normal_exists_closure_subset ((isClosed_supp a).sdiff ht) hs h
  refine Submodule.mem_sup.mpr
    ⟨cochainComplex.indicator U * a, ⟨ha.1.mul_left _, ?_⟩, cochainComplex.indicator Uᶜ * a, ⟨ha.1.mul_left _, ?_⟩, ?_⟩
  · apply (supp_mul_left ..).trans
    rw [supp_indicator]
    exact hcl
  · apply (supp_mul ..).trans
    rw [supp_indicator, hU.isClosed_compl.closure_eq]
    exact fun _ hx => Classical.byContradiction fun hn => hx.1 (hsub ⟨hx.2,hn⟩)
  · rw [cochainComplex.indicator_compl, sub_mul, add_sub_cancel, one_mul]

variable (X)

/-- Cosheaf of Alexander–Spanier cochains with compact support. -/
@[expose] def spread : SupportCosheaf X (cochainComplex X) where
  subspace U := within U
  inf U V := within_inter ..
  sSup := by
    refine preserves_sSup (fun U : Opens X => within (U : Set X)) ?_ ?_ ?_ ?_
    · exact fun _ _ => mono
    · exact within_empty
    · exact fun U V => (within_union U.isOpen V.isOpen).le
    · intro ι _ U hu a ha
      have hs : supp a ⊆ ⋃ i, (U i : Set X) := by
        rw [← Opens.coe_iSup]
        exact ha.2
      obtain ⟨i,h⟩ := ha.1.isCompact.elim_directed_cover _ (fun i => (U i).isOpen) hs hu
      exact (le_iSup (fun i => within (U i : Set X)) i) ⟨ha.1,h⟩

theorem graded : (spread X).Graded where
  d := d_mem
  p n _ _ h := p_mem h n

variable {X}

theorem mem_spread {U : Opens X} {a : cochainComplex X} :
    a ∈ (spread X).subspace U ↔ compactSupport a ∧ supp a ⊆ (U : Set X) := Iff.rfl

@[simp] theorem mem_spread_top {a : cochainComplex X} :
    a ∈ (spread X).subspace ⊤ ↔ compactSupport a :=
  mem_within_univ

theorem within_iUnion {ι : Type*} {U : ι → Set X} (h : ∀ i, IsOpen (U i)) :
    within (⋃ i, U i) = ⨆ i, within (U i) := by
  have k := (spread X).iSup (fun i => ⟨U i,h i⟩)
  change within (X := X) ↑(⨆ i, (⟨U i,h i⟩ : Opens X) : Opens X) = _ at k
  rw [Opens.coe_iSup] at k
  exact k

end Yamabe.Cohomology.AlexanderSpanier.Ac

end

end

end OAI
