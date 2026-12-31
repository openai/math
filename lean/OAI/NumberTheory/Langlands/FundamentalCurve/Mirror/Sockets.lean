module
public import OAI.NumberTheory.Langlands.GradeTensor
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AF

/-! Tensor grading operations. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open CategoryTheory.Langlands
open scoped Ac
set_option autoImplicit false

variable {C : Ac.{0}} [Abel C] [Tensor C] [TensorExact C]
variable {ι κ : Type} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
variable {X Y X' Y' Z W Z' W' : C}
variable {G : Grading X Y ι} {G' : Grading X' Y' ι}
variable {H : Grading Z W κ} {H' : Grading Z' W' κ}

lemma maps_right (H : Grading Z W κ) {f g} (h : G.Maps G' f g) :
    (G.tensor H).Maps (G'.tensor H) (f ▷ₐ Z) (g ▷ₐ W) := by
  let a : AT (tLeft Y) (tLeft Y') := {
    app _ := g ▷ₐ _
    natural _ := (wl_seq_wr ..).trans (wr_seq_wl ..).symm
  }
  rintro ⟨i,j⟩ x y ⟨z,hx,hy⟩
  exact ⟨_,(tRight Z).relMap_maps (h i) hx,a.relMap_maps (H.cut j) hy⟩

lemma maps_left (G : Grading X Y ι) {f g} (h : H.Maps H' f g) :
    (G.tensor H).Maps (G.tensor H') (X ◁ₐ f) (Y ◁ₐ g) := by
  let a : AT (tRight Z) (tRight Z') :=
    ⟨fun _ => _ ◁ₐ f,fun _ => (wr_seq_wl ..).trans (wl_seq_wr ..).symm⟩

  rintro ⟨i,j⟩ x y ⟨z,hx,hy⟩
  exact ⟨_,a.relMap_maps (G.cut i) hx,(tLeft Y).relMap_maps (h j) hy⟩

lemma maps_tensor {f g f' g'} (a : G.Maps G' f g) (b : H.Maps H' f' g') :
    (G.tensor H).Maps (G'.tensor H') (f ⊗ₐ f') (g ⊗ₐ g') := by
  simpa only [wr_seq_wl] using (maps_right H a).seq (maps_left G' b)

lemma filtered_tensor {f f'} (a : G.Filtered G' f) (b : H.Filtered H' f') :
    (G.tensor H).Filtered (G'.tensor H') (f ⊗ₐ f') :=
  (maps_tensor a.maps b.maps).filtered


omit [Tensor C] [TensorExact C] in
private lemma partwise {α β : Type} [SemilatticeSup β] [OrderBot β] [Fintype α]
    (U : Split X α) {s : Set α} (f : Sb X → β) (hb : f ⊥ = ⊥)
    (hs : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    {B} (h : ∀ i ∈ s, f (U.block i) ≤ B) : f (U.part s) ≤ B := by
  classical
  rw [← Set.coe_toFinset s,Split.part_finset]
  let g : SupBotHom (Sb X) β := ⟨⟨f,hs⟩,hb⟩
  change g _ ≤ B
  rw [map_finset_sup]
  exact Finset.sup_le fun i hi => h i (Set.mem_toFinset.mp hi)

lemma part_tensor (G : Grading X Y ι) (H : Grading Z W κ)
    (s : Set ι) (t : Set κ) (u : Set (ι ×ₗ κ))
    (hu : ∀ i j, toLex (i,j) ∈ u ↔ i ∈ s ∧ j ∈ t) :
    (G.tensor H).split.part u = (G.split.part s).tensor (H.split.part t) := by
  apply le_antisymm
  · refine Split.part_le _ _ ?_
    rintro ⟨i,j⟩ h
    obtain ⟨a,b⟩ := (hu i j).mp h
    exact (G.tensor_block H i j).le.trans
      (Sb.tensor_mono (G.split.block_le_part a) (H.split.block_le_part b))
  · refine partwise _ (fun x => x.tensor _) (by simp) (fun _ _ => Sb.sup_tensor ..) (fun i a =>
      partwise _ _ (by simp) (fun _ _ => Sb.tensor_sup ..) fun j b => ?_)
    rw [←G.tensor_block]
    exact Split.block_le_part _ ((hu i j).mpr ⟨a,b⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
