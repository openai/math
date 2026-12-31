module

public import OAI.NumberTheory.Langlands.Layout.Carves
public import Mathlib.Data.Finset.Lattice.Fold

import OAI.NumberTheory.Langlands.SplitFinite
import OAI.NumberTheory.Langlands.RelA.Rank
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Carving joins

To carve a finite join it suffices that each component is covered by the
push of one block. Jointly the cost is still only the layout defect.
-/

public section

namespace OAI.NumberTheory.Langlands.Layout

variable {C : Ac} [Abel C] (ℓ : Length C ℝ) {X : C} {ι κ : Type*}

variable (L : Layout X ι)

theorem carves_sup (A : κ → Sb X) (s : Finset κ) (f : κ → ι)
    (h : ∀ i ∈ s, A i ≤ L.pack.push (L.split.block (f i))) :
    L.Carves ℓ (s.sup A) (L.defect ℓ) := by
  let S := s.sup A
  let B i := L.split.block (f i) ⊓ L.pack.pull S
  refine ⟨s.sup B, Split.Stable.finset_sup
    (fun _ _ => L.split.stable_of_le_block _ inf_le_left), ?_⟩
  have h₁ : S ≤ L.pack.push (s.sup B) := by
    refine Finset.sup_le fun i hi => le_trans ?_ (L.pack.push_mono (Finset.le_sup (f := B) hi))
    intro x hx
    obtain ⟨y, hy, hr⟩ := h i hi hx
    exact ⟨y, ⟨hy, x, Finset.le_sup (f := A) hi hx, hr⟩, hr⟩
  have h₂ : L.pack.push (s.sup B) ≤ S ⊔ L.pack.mulVal := by
    have hb : s.sup B ≤ L.pack.pull S := Finset.sup_le fun _ _ => inf_le_right
    apply (L.pack.push_mono hb).trans
    rw [RelA.push_pull]
    exact sup_le_sup_right inf_le_left _
  change ℓ.sbDist _ S ≤ _
  rw [Length.sbDist_comm, ℓ.sbDist_of_le h₁, sub_le_iff_le_add', defect]
  exact (ℓ.sb_mono h₂).trans ((ℓ.sb_sup_le ..).trans
    (add_le_add le_rfl (L.pack.mulVal_le_defect ℓ)))

variable {ℓ L}

theorem Carves.near {S T} {ε δ}
    (h : L.Carves ℓ S ε) (hd : ℓ.sbDist S T ≤ δ) : L.Carves ℓ T (ε + δ) := by
  obtain ⟨A, ha, he⟩ := h
  exact ⟨A, ha, (ℓ.sbDist_triangle _ S T).trans (add_le_add he hd)⟩

end OAI.NumberTheory.Langlands.Layout
