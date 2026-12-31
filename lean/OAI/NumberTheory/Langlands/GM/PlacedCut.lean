module

public import OAI.NumberTheory.Langlands.Placed
public import OAI.NumberTheory.Langlands.GM.Cuts
import OAI.NumberTheory.Langlands.GM.CutCoeff
import OAI.NumberTheory.Langlands.GM.WordCoeff

/-!
# Every placed matrix group cut out by invariant tensors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


open LAG

theorem Placed.hasCut {G : Subgroup (Gl ι ℂ)} (p : Placed G) : HasCut G := by
  classical
  let := isNoetherianRing_coord ℂ (Gl ι ℂ)
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian (vanIdeal ℂ (G : Set (Gl ι ℂ)))
  have hS' := Submodule.span_le.mp hS.le
  let T := S.image Subtype.val
  have hT : ∀ f ∈ T, IsCoeff id f ∧ ∀ x ∈ G, f x = 0 := by
    intro f hf
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨coeff_gl (regular_iff_mem.mpr q.property), mem_vanIdeal.mp (hS' hq)⟩
  obtain ⟨_,_,_,s,hs⟩ := locks_detect_finite (fun _ => p.star_mem) T hT
  refine ⟨_,_,_,s,⟨fun g hg => p.closed ?_⟩⟩
  have h : vanIdeal ℂ (G : Set (Gl ι ℂ)) ≤ vanIdeal ℂ {g} := by
    rw [← hS]
    refine Submodule.span_le.mpr fun q hq => mem_vanIdeal.mpr ?_
    rintro _ rfl
    exact hs _ hg _ (Finset.mem_image_of_mem _ hq)
  exact vanIdeal_le_iff.mp h rfl
