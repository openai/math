module

public import OAI.NumberTheory.Langlands.TriCat.Cuff
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Cuffs: transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory Limits
open scoped ZeroObject

variable {C D : TriCat} {F : C ⥤ D} {X Y X' Y' : C}
    {p d : X ⟶ X} {q : X ⟶ Y} {p' d' : X' ⟶ X'} {q' : X' ⟶ Y'}

lemma CuffPair.cuff (h : CuffPair p q d) : Cuff p q := ⟨_, h⟩
lemma Cuff.cuffed (h : Cuff p q) : Cuffed q := ⟨_, h⟩
lemma Cuffed.chain (h : Cuffed q) : CuffChain q := .single h
lemma Cuff.chain (h : Cuff p q) : CuffChain q := h.cuffed.chain
lemma CuffPair.chain (h : CuffPair p q d) : CuffChain q := h.cuff.chain

lemma Cuff.pq (h : Cuff p q) : p ≫ q = 0 := by
  obtain ⟨_, _, _, a, b, _, k, rfl, _⟩ := h
  rw [Category.assoc, k.comp, comp_zero]

lemma CuffPair.map (h : CuffPair p q d) (hf : Exact F) :
    CuffPair (F.map p) (F.map q) (F.map d) := by
  obtain ⟨_, _, _, _, k, l, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, hf k, hf l, (F.map_comp ..).symm, (F.map_comp ..).symm⟩

lemma Cuff.map (h : Cuff p q) (hf : Exact F) : Cuff (F.map p) (F.map q) := by
  obtain ⟨_, k⟩ := h
  exact (k.map hf).cuff

lemma Cuffed.map (h : Cuffed q) (hf : Exact F) : Cuffed (F.map q) := by
  obtain ⟨_, k⟩ := h
  exact (k.map hf).cuffed

lemma CuffChain.map (h : CuffChain q) (hf : Exact F) : CuffChain (F.map q) := by
  induction h with
  | single k => exact (k.map hf).chain
  | comp _ _ i j => rw [F.map_comp]; exact i.comp j

lemma CuffPair.of_iso (h : CuffPair p q d) (i : X ≅ X') (j : Y ≅ Y')
    (hp : p ≫ i.hom = i.hom ≫ p') (hq : q ≫ j.hom = i.hom ≫ q')
    (hd : d ≫ i.hom = i.hom ≫ d') : CuffPair p' q' d' := by
  obtain ⟨r, Z, a, b, k, l, rfl, rfl⟩ := h
  refine ⟨j.inv ≫ r ≫ i.hom, Z, i.inv ≫ a, b ≫ i.hom, k.of_iso j i (.refl _),
    l.of_iso (.refl _) i j (by simp) hq, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc a, hp, i.inv_hom_id_assoc]
  · rw [← cancel_epi i.hom, ← Category.assoc, ← hq, Category.assoc,
      j.hom_inv_id_assoc, ← Category.assoc, hd]

lemma Cuff.of_iso (h : Cuff p q) (i : X ≅ X') (j : Y ≅ Y')
    (hp : p ≫ i.hom = i.hom ≫ p') (hq : q ≫ j.hom = i.hom ≫ q') : Cuff p' q' := by
  obtain ⟨d, k⟩ := h
  exact ⟨i.inv ≫ d ≫ i.hom, k.of_iso i j hp hq (by simp)⟩

lemma Cuffed.of_iso (h : Cuffed q) (i : X ≅ X') (j : Y ≅ Y')
    (hq : q ≫ j.hom = i.hom ≫ q') : Cuffed q' := by
  obtain ⟨p, k⟩ := h
  exact ⟨i.inv ≫ p ≫ i.hom, k.of_iso i j (by simp) hq⟩

lemma CuffPair.id (X : C) : CuffPair 0 (𝟙 X) (𝟙 X) :=
  ⟨_, 0, _, _, C.id₁ X, C.id₂ X, zero_comp, Category.id_comp _⟩

lemma CuffPair.iso (e : X ≅ Y) : CuffPair 0 e.hom (𝟙 X) :=
  (CuffPair.id X).of_iso (.refl _) e (by simp) (by simp) (by simp)
lemma Cuff.iso (e : X ≅ Y) : Cuff 0 e.hom := (CuffPair.iso e).cuff
lemma CuffChain.iso (e : X ≅ Y) : CuffChain e.hom := (Cuff.iso e).chain

lemma CuffChain.of_iso (h : CuffChain q) (i : X ≅ X') (j : Y ≅ Y')
    (hq : q ≫ j.hom = i.hom ≫ q') : CuffChain q' := by
  have k := (CuffChain.iso i.symm).comp (h.comp (.iso j))
  simpa [hq] using k

end OAI.NumberTheory.Langlands.TriCat
