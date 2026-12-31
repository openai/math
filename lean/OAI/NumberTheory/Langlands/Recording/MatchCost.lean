module

public import OAI.NumberTheory.Langlands.Recording.Matched
public import OAI.NumberTheory.Langlands.CylinderScore
import OAI.NumberTheory.Langlands.AllLength

/-! # Basic properties of matching displacement -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.matchMotion

open CategoryTheory.Langlands

open scoped Ac
open Equiv

variable {C : Ac.{0}} [Tensor C] {I S : Type} [Finite I] [Finite S]
    {A : Room I C} {f g : A.End}

def iso (X : S → C) (p : S → Perm I) (hf : A.Auto f) :=
  matchedIso X p (fun i j => (hf i j).iso)

lemma iso_hom (X : S → C) (p : S → Perm I) (hf : A.Auto f) :
    (iso X p hf).hom = matched X p f := rfl

variable [Abel C] [Measured C] [TensorMeasured C]

lemma pos_slot (h : A.Pos) : 0 < len C A.slot := by
  let := Fintype.ofFinite I
  rw [Room.slot, len_tObj, len_tAll, len_tAll]
  exact mul_pos (Finset.prod_pos fun i _ => h.1 i) (Finset.prod_pos fun j _ => h.2 j)

variable [LengthComplete C] {X : S → C}
    (p : S → Perm I) (F : Score (Sb (bipro X)))

lemma cost_eq (hf : A.Auto f) :
    (matchMotion p F).cost A f = (iso X p hf).cost (F.cylinder A.slot) (F.cylinder A.slot) := by
  dsimp only [matchMotion]
  rw [dite_eq_left hf]
  rfl

lemma cost_of_hom (hf : A.Auto f) (e : IsoA _ _) (he : e.hom = matched X p f) :
    (matchMotion p F).cost A f = e.cost (F.cylinder A.slot) (F.cylinder A.slot) := by
  rw [cost_eq _ _ hf, show e = iso X p hf from IsoA.ext he]

lemma cost_nonneg (hf : A.Auto f) : 0 ≤ (matchMotion p F).cost A f := by
  rw [cost_eq _ _ hf]
  exact IsoA.cost_nonneg ..

lemma cost_seq (h : F.L2) (hf : A.Auto f) (hg : A.Auto g) :
    (matchMotion p F).cost A (fun i j => f i j ≫ₐ g i j) ≤
      (matchMotion p F).cost A f + (matchMotion p F).cost A g := by
  have hfg : A.Auto (fun i j => f i j ≫ₐ g i j) := fun i j => (hf i j).seq (hg i j)
  rw [cost_of_hom _ _ hfg ((iso X p hf).trans (iso X p hg)) (matched_seq X p f g).symm,
      cost_eq _ _ hf, cost_eq _ _ hg]
  exact IsoA.cost_trans _ _ (h.cylinder _) (h.cylinder _) (h.cylinder _)

attribute [local instance_reducible] Room.slot

lemma cost_left (A : Room I C) (a : ∀ i, Mor (A.left i) (A.left i))
    (ha : ∀ i, (a i).IsIso) :
    (matchMotion p F).cost A (A.ofLeft a) = 0 := by
  let e : IsoA A.slot A.slot :=
    (tAllIso (fun i => (ha i).iso)).tensor (tAllIso (fun j => .refl (A.right j)))
  have hf : A.Auto (A.ofLeft a) := fun i j =>
    ((ha i).iso.tensor (.refl (A.right j))).hom_isIso
  rw [cost_of_hom _ _ hf ((IsoA.refl _).tensor e)
    (matched_local X p a (fun j => aid (A.right j))).symm]
  exact IsoA.cost_eq_zero _ _ _ (IsoA.refl_tensor_score ..)

end OAI.NumberTheory.Langlands.Recording.matchMotion
