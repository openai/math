module

public import OAI.NumberTheory.Langlands.Recording.Record
import OAI.CategoryTheory.Langlands.AllBasic
import OAI.CategoryTheory.Langlands.AllMul
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Splitting off boosters on the whole slot -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Room.Boost

open CategoryTheory.Langlands

open scoped Ac
open Equiv

variable {C : Ac.{0}} [Tensor C] {I : Type} [Finite I]

/-- Auxiliary: given splitting isos on cells, split their tensor product. -/
def batch {W X Y : I → C} (e : ∀ i, IsoA (W i) (X i ⊗ₒ Y i)) :
    IsoA (tAll W) (tAll X ⊗ₒ tAll Y) :=
  (tAllIso e).trans (tAllMul X Y).symm

lemma batch_mul {W X Y : I → C} (e : ∀ i, IsoA (W i) (X i ⊗ₒ Y i)) :
    (batch e).hom ≫ₐ (tAllMul X Y).hom = tAllMap (fun i => (e i).hom) := by
  simp [batch]

lemma batch_square {W X Y W' X' Y' : I → C}
    (e : ∀ i, IsoA (W i) (X i ⊗ₒ Y i)) (e' : ∀ i, IsoA (W' i) (X' i ⊗ₒ Y' i))
    (w : ∀ i, Mor (W i) (W' i)) (f : ∀ i, Mor (X i) (X' i)) (g : ∀ i, Mor (Y i) (Y' i))
    (h : ∀ i, w i ≫ₐ (e' i).hom = (e i).hom ≫ₐ f i ⊗ₐ g i) :
    tAllMap w ≫ₐ (batch e').hom = (batch e).hom ≫ₐ tAllMap f ⊗ₐ tAllMap g := by
  rw [← (tAllMul X' Y').hom_isIso.cancel_right, Mor.seq_assoc, batch_mul, Mor.seq_assoc,
    tAllMul_nat, ← Mor.seq_assoc, batch_mul, ← tAllMap_seq, ← tAllMap_seq]
  exact congrArg tAllMap (funext h)

lemma batch_perm {W X Y : I → C} (e : ∀ i, IsoA (W i) (X i ⊗ₒ Y i)) (π : Perm I) :
    (tAllPerm W π).hom ≫ₐ (batch (fun i => e (π i))).hom =
      (batch e).hom ≫ₐ (tAllPerm X π).hom ⊗ₐ (tAllPerm Y π).hom := by
  rw [← (tAllMul ..).hom_isIso.cancel_right, Mor.seq_assoc, batch_mul,
    Mor.seq_assoc, ← tAllMul_perm, ← Mor.seq_assoc, batch_mul, tAllPerm_nat]

attribute [local instance_reducible] Room.slot

variable {A : Room I C} (b : A.Boost)

def slotSplit : IsoA b.target.slot (A.slot ⊗ₒ b.extra.slot) :=
  ((batch b.left).tensor (batch b.right)).trans (tInterchange ..)

private lemma batch_pair (π : Perm I) :
    (tAllMul b.target.left (fun i => b.target.right (π i))).hom ≫ₐ
      (batch (fun i => b.pairIso i (π i))).hom =
    (batch b.left).hom ⊗ₐ (batch (fun i => b.right (π i))).hom ≫ₐ
      (tInterchange ..).hom ≫ₐ (tAllMul ..).hom ⊗ₐ (tAllMul ..).hom := by
  rw [← (tAllMul ..).hom_isIso.cancel_right, Mor.seq_assoc, batch_mul, Mor.seq_assoc,
      Mor.seq_assoc, ← tAllMul_interchange, ← Mor.seq_assoc, ← tMap_seq,
      batch_mul, batch_mul, ← Mor.seq_assoc, tAllMul_nat, Mor.seq_assoc, ← tAllMap_seq]
  rfl

lemma slotSplit_pair (π : Perm I) :
    (b.target.pairUp π).hom ≫ₐ (batch (fun i => b.pairIso i (π i))).hom =
    b.slotSplit.hom ≫ₐ (A.pairUp π).hom ⊗ₐ (b.extra.pairUp π).hom := by
  simp only [slotSplit, Room.pairUp, IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom,
    Mor.seq_assoc]
  rw [batch_pair, ← Mor.seq_assoc, ← tMap_seq, Mor.aid_seq, batch_perm, tMap_seq,
    ← Mor.seq_assoc (tInterchange ..).hom,
    ← tInterchange_nat _ (aid _) (tAllPerm _ π).hom,
    tMap_aid, Mor.seq_assoc, ← Mor.seq_assoc ((batch _).hom ⊗ₐ (batch _).hom),
    ← tMap_seq, Mor.seq_aid]

end OAI.NumberTheory.Langlands.Recording.Room.Boost
