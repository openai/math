module

public import OAI.NumberTheory.Langlands.Recording.Model
import OAI.CategoryTheory.Langlands.AllBasic
import OAI.CategoryTheory.Langlands.AllMul
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! # Basic algebra of action on matched slots -/

public section
namespace OAI.NumberTheory.Langlands.Recording

open CategoryTheory.Langlands
open scoped Ac
open Equiv bipro

variable {C : Ac.{0}} [Tensor C] {S I : Type} [Finite S] [Finite I]
variable (X : S → C) {U V W : C}

lemma sector_ext_out {f g : Mor (bipro X ⊗ₒ U) V}
    (h : ∀ s, incl X s ▷ₐ U ≫ₐ f = incl X s ▷ₐ U ≫ₐ g) : f = g :=
  ((tRight U).mapBipro (biproData X)).ext_out h

lemma sector_ext_in {f g : Mor V (bipro X ⊗ₒ U)}
    (h : ∀ s, f ≫ₐ proj X s ▷ₐ U = g ≫ₐ proj X s ▷ₐ U) : f = g :=
  ((tRight U).mapBipro (biproData X)).ext_in h

lemma incl_bySector (f : S → Mor U V) (s : S) :
    incl X s ▷ₐ U ≫ₐ bySector X f = incl X s ⊗ₐ f s := by
  change (tRight U).map (incl X s) ≫ₐ _ = _
  erw [bySector, ← Mor.seq_assoc, AF.incl_biproIso_hom, incl_map_seq,
    AF.incl_biproIso_inv (tRight V) X s]
  exact wl_seq_wr ..

lemma bySector_proj (f : S → Mor U V) (s : S) :
    bySector X f ≫ₐ proj X s ▷ₐ V = proj X s ⊗ₐ f s := by
  change _ ≫ₐ (tRight V).map (proj X s) = _
  erw [bySector, Mor.seq_assoc, Mor.seq_assoc, AF.biproIso_inv_proj, map_proj,
    ← Mor.seq_assoc, AF.biproIso_hom_proj (tRight U) X s]
  exact wr_seq_wl ..

lemma bySector_const (f : Mor U V) :
    bySector X (fun _ => f) = bipro X ◁ₐ f :=
  sector_ext_out X fun s => by rw [incl_bySector, wr_seq_wl]

lemma bySector_seq (f : S → Mor U V) (g : S → Mor V W) :
    bySector X (fun s => f s ≫ₐ g s) = bySector X f ≫ₐ bySector X g := by
  refine sector_ext_out X fun s => ?_
  rw [incl_bySector, ← Mor.seq_assoc, incl_bySector, ← wl_seq_wr (incl X s) (f s),
    Mor.seq_assoc, incl_bySector, ← tMap_seq, Mor.aid_seq]

attribute [local instance_reducible] Room.slot

variable (π : Perm I) {A B B' : Room I C}

lemma slotMap_seq (f : ∀ i, Mor (A.pair i (π i)) (B.pair i (π i)))
    (g : ∀ i, Mor (B.pair i (π i)) (B'.pair i (π i))) :
    slotMap π (fun i => f i ≫ₐ g i) = slotMap π f ≫ₐ slotMap π g := by
  simp [slotMap, tAllMap_seq]

lemma slotMap_zero (f : ∀ i, Mor (A.pair i (π i)) (B.pair i (π i)))
    (i) (h : f i = 0) : slotMap π f = 0 := by simp [slotMap, tAllMap_zero f i h]

lemma Room.pairUp_nat
    (f : ∀ i, Mor (A.left i) (B.left i)) (g : ∀ j, Mor (A.right j) (B.right j)) :
    tAllMap f ⊗ₐ tAllMap g ≫ₐ (B.pairUp π).hom =
      (A.pairUp π).hom ≫ₐ tAllMap (fun i => f i ⊗ₐ g (π i)) := by
  unfold Room.slot Room.pairUp
  simp only [IsoA.trans_hom, IsoA.tensor, IsoA.refl_hom]
  rw [← Mor.seq_assoc, ← tMap_seq, Mor.seq_aid, tAllPerm_nat, Mor.seq_assoc,
    ← tAllMul_nat f (fun i => g (π i)), ← Mor.seq_assoc, ← tMap_seq, Mor.aid_seq]

lemma slotMap_local
    (f : ∀ i, Mor (A.left i) (B.left i)) (g : ∀ j, Mor (A.right j) (B.right j)) :
    slotMap (A:=A) (B:=B) π (fun i => f i ⊗ₐ g (π i)) = tAllMap f ⊗ₐ tAllMap g := by
  rw [slotMap, ← Mor.seq_assoc, ← Room.pairUp_nat]
  simp

variable (p : S → Perm I)

lemma matched_seq
    (f : ∀ i j, Mor (A.pair i j) (B.pair i j))
    (g : ∀ i j, Mor (B.pair i j) (B'.pair i j)) :
    matched X p (fun i j => f i j ≫ₐ g i j) = matched X p f ≫ₐ matched X p g := by
  simp only [matched, slotMap_seq, bySector_seq]

lemma matched_zero (f : ∀ i j, Mor (A.pair i j) (B.pair i j))
    (i) (h : ∀ j, f i j = 0) : matched X p f = 0 := by
  simp [matched, fun s => slotMap_zero (p s) (fun i => f i _) i (h _), bySector_const]

lemma matched_local
    (f : ∀ i, Mor (A.left i) (B.left i)) (g : ∀ j, Mor (A.right j) (B.right j)) :
    matched (A:=A) (B:=B) X p (fun i j => f i ⊗ₐ g j) =
      bipro X ◁ₐ (tAllMap f ⊗ₐ tAllMap g) := by
  simp_rw [matched, fun s => slotMap_local (p s) f g, bySector_const]

lemma matched_aid (A : Room I C) :
    matched X p (fun i j => aid (A.pair i j)) = aid _ := by
  simp [matched, slotMap, bySector_const]

lemma Room.Auto.matched {f : A.End} (h : A.Auto f) :
    (Recording.matched X p f).IsIso :=
  (matchedIso X p (fun i j => (h i j).iso)).hom_isIso

end OAI.NumberTheory.Langlands.Recording
