module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel.Parcel

/-!
# Picking product orders
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel
open Filter
open scoped Ac

lemma sort {α β γ : Type*} (l : Finset α) (k : Finset β) (S : Set γ)
    (R : α → β → γ → Prop)
    (h : ∀ x ∈ l, ∀ y ∈ k, ∃ z ∈ S, R x y z) :
    ∃ p : Finset γ, (∀ z ∈ p, z ∈ S) ∧ p.card ≤ l.card * k.card ∧
      ∀ x ∈ l, ∀ y ∈ k, ∃ z ∈ p, R x y z := by
  classical
  let b := (l ×ˢ k)
  have : ∀ w : ↥b, ∃ z ∈ S, R w.val.1 w.val.2 z :=
    fun w => h _ (Finset.mem_product.mp w.prop).1 _ (Finset.mem_product.mp w.prop).2
  choose f hf hr using this
  refine ⟨b.attach.image f, ?_, Finset.card_image_le.trans ?_, ?_⟩
  · intro z hz
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    exact hf w
  · simp [b]
  · intro x hx y hy
    let w : ↥b := ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩⟩
    exact ⟨f w, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hr w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel
