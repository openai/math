module

public import OAI.NumberTheory.Langlands.LatticeModifications.EnamelTail

/-!
# Lists of enamelled pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {A B D : FB C} {W h : ℝ}
  (e : IsoA (A ⊗ₒ B) D)
  {x x' : Sb (win W A)} {y y' : Sb (win W B)}

private lemma sample {I J : Type*} [SemilatticeSup J] [OrderBot J] {K : Type*}
    (s : Finset I) (f : I → J) (g : K → J) (P : K → Prop)
    (h : ∀ i ∈ s, ∃ k, P k ∧ f i = g k) :
    ∃ t : Finset K, t.card ≤ s.card ∧ (∀ k ∈ t, P k) ∧ s.sup f = t.sup g := by
  classical
  choose k kp ke using (fun i : {i // i ∈ s} => h i i.2)
  refine ⟨s.attach.image k, Finset.card_image_le.trans_eq Finset.card_attach, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact kp i
  · rw [Finset.sup_image]
    simp_rw [Function.comp_def, ← ke, Finset.sup_attach]

variable (hw : 0 ≤ W) {I J K : Type*}

include hw

lemma enamel_sample (s : Finset I) (t : Finset J)
    (x : I → Sb (win W A)) (y : J → Sb (win W B)) (z : K → Sb (win W D))
    (hx : ∀ i ∈ s, Killed h (x i).obj) (hy : ∀ j ∈ t, Killed h (y j).obj)
    (P : K → Prop)
    (H : ∀ i ∈ s, ∀ j ∈ t, ∃ k, P k ∧ enamel e h (x i) (y j) = z k) :
    ∃ l : Finset K, l.card ≤ s.card * t.card ∧ (∀ k ∈ l, P k) ∧
      enamel e h (s.sup x) (t.sup y) = l.sup z := by
  let f (p : I × J) := facet h (x p.1) (y p.2)
  have eq : facet h (s.sup x) (t.sup y) = (s ×ˢ t).sup f := by
    rw [facet_finSup_left hw hx (killed_cut_finSup hy), Finset.sup_product_left]
    exact Finset.sup_congr rfl fun i hi => facet_finSup_right hw (hx i hi) hy
  let g := ((win W).iso e).sub
  change ∃ l : Finset K, _ ∧ _ ∧ g (facet h (s.sup x) (t.sup y)) = l.sup z
  rw [eq, map_finset_sup, ← Finset.card_product]
  apply sample
  rintro ⟨i, j⟩ h
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp h
  exact H i hi j hj

end OAI.NumberTheory.Langlands.LatticeModifications
