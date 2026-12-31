module

public import OAI.NumberTheory.Langlands.Recording.Spectator
import OAI.NumberTheory.Langlands.SpectatorLift
import OAI.NumberTheory.Langlands.Recording.Desk.DeskComponent
import OAI.CategoryTheory.Langlands.AllMul
import OAI.CategoryTheory.Langlands.AllSplitPerm
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Proof of spectator law

Peel the fixed pairs off all matching isomorphisms. Full desk grading
then identifies with a shuffle product of residual desk grading and
the grading on these fixed pairs. Hence the latter are spectators even
through the record steps (`cut_reindex_prod`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Spectator

open CategoryTheory.Langlands

open scoped Ac
open Equiv Desk

variable {C : Ac.{0}} [Tensor C]
variable {I J K L S : Type}
variable (e f : J ⊕ K ≃ I)

def parts : Answer I L ≃ Answer J L × Answer K L :=
  ofLex.trans <| (Equiv.arrowCongr e.symm (.refl L)).trans <|
    (sumArrowEquivProdArrow ..).trans (prodCongr toLex toLex)

variable [Finite I] [Finite J] [Finite K] [Finite S]

omit [Finite J] [Finite K] in
lemma mono_parts [LinearOrder I] [LinearOrder J] [LinearOrder K] [LinearOrder L]
    (hl : StrictMono fun j => e (.inl j)) (hr : StrictMono fun k => e (.inr k)) :
    Monotone (parts (L := L) e).symm := by
  rintro x y h
  obtain ⟨x,rfl⟩ := (parts e).surjective x
  obtain ⟨y,rfl⟩ := (parts e).surjective y
  rw [symm_apply_apply, symm_apply_apply]
  refine le_of_not_gt ?_
  rintro ⟨i, h₁, h₂⟩
  obtain ⟨j|k,rfl⟩ := e.surjective i
  · exact not_lt_of_ge h.1 ⟨j, fun _ h => h₁ _ (hl h), h₂⟩
  · exact not_lt_of_ge h.2 ⟨k, fun _ h => h₁ _ (hr h), h₂⟩

variable (R : Desk C I L)

abbrev small := R.restrict fun j => e (.inl j)
abbrev fixed := R.restrict fun k => e (.inr k)

def splitSlot : IsoA R.slot ((small e R).slot ⊗ₒ rest e R.pair) :=
  ((tAllSplit R.left e).tensor (tAllSplit (fun _ => R.right) f)).trans <|
    (tInterchange ..).trans ((IsoA.refl _).tensor (tAllMul ..))

lemma split_match {p : Perm I} {q : Perm J} (hp : Factors e f p q) :
    (R.matchIso p).hom ≫ₐ (tAllSplit R.pair e).hom =
      (splitSlot e f R).hom ≫ₐ ((small e R).matchIso q).hom ▷ₐ _ := by
  have u := congrArg IsoA.hom (tAllPerm_split_const R.right _ _ _ _ hp.inl hp.inr)
  simp only [matchIso, splitSlot, IsoA.trans_hom, IsoA.tensor_hom,
    IsoA.refl_hom, Mor.seq_assoc] at *
  erw [tAllMul_split, ← raₐ% tMap_seq, Mor.aid_seq, u]
  unfold tInterchange
  strings!

lemma split_match_inv {p : Perm I} {q : Perm J} (hp : Factors e f p q) :
    (R.matchIso p).inv ≫ₐ (splitSlot e f R).hom =
      (tAllSplit R.pair e).hom ≫ₐ ((small e R).matchIso q).inv ▷ₐ _ := by
  apply (R.matchIso p).hom_isIso.cancel_left.mp
  erw [IsoA.hom_inv_seq, ← Mor.seq_assoc, split_match _ _ R hp, Mor.seq_assoc,
    ← tMap_seq, IsoA.hom_inv,
    Mor.aid_seq, tMap_aid, Mor.seq_aid]

lemma split_inc {p : Perm I} {q : Perm J} (hp : Factors e f p q) (l : Answer I L) :
    (R.sheets.inc l ≫ₐ (R.matchIso p).inv) ≫ₐ (splitSlot e f R).hom =
      (tAllSplit (R.leaf (ofLex l)) e).hom ≫ₐ
        ((small e R).sheets.inc (parts e l).1 ≫ₐ ((small e R).matchIso q).inv) ⊗ₐ
          (fixed e R).sheets.inc (parts e l).2 := by
  rw [Mor.seq_assoc, split_match_inv _ _ R hp]
  erw [raₐ% tAllSplit_nat (fun i => (R.sheet i).inc (ofLex l i)), ← tMap_seq, Mor.seq_aid]
  rfl

variable (X : S → C)

lemma split_read (l : Answer I L) :
    R.sheets.read l ≫ₐ (tAllSplit (R.cell (ofLex l)) e).hom =
      (tAllSplit (R.leaf (ofLex l)) e).hom ≫ₐ
        (small e R).sheets.read (parts e l).1 ⊗ₐ (fixed e R).sheets.read (parts e l).2 :=
  tAllSplit_nat (fun i => (R.sheet i).read (ofLex l i)) e

lemma incl_split (Y : I → C) (s : S) :
    bipro.incl _ s ≫ₐ (split e X Y).hom =
      X s ◁ₐ (tAllSplit Y e).hom ≫ₐ (tAssoc ..).inv ≫ₐ
      bipro.incl (fun s => X s ⊗ₒ (tAll fun j => Y (e (.inl j)))) s ▷ₐ _ := by
  unfold split
  erw [IsoA.trans_hom, IsoA.symm_hom, bipro.iso_hom, bipro.incl_map_seq,
    AF.incl_biproIso_inv (tRight (rest e Y)) (fun s => X s ⊗ₒ tAll fun j => Y (e (.inl j))),
    IsoA.trans_hom, Mor.seq_assoc]
  rfl

variable {p : S → Perm I} {q : S → Perm J}

def am (Z : C) :
    IsoA (Z ⊗ₒ R.slot) ((Z ⊗ₒ (small e R).slot) ⊗ₒ rest e R.pair) :=
  ((IsoA.refl Z).tensor (splitSlot e f R)).trans (tAssoc ..).symm

lemma link (hp : ∀ s, Factors e f (p s) (q s)) :
    (R.layers X p).Link
      ((Layers.prod (tensorBi C) ((small e R).layers X q) (fixed e R).sheets).reindex (parts e))
      (am e f R (bipro X)) (fun l => split e X (R.cell (ofLex l))) := by
  intro l
  refine ⟨split e X (R.leaf (ofLex l)), ?_, ?_⟩
  · change _ = (split e X (R.leaf (ofLex l))).hom ≫ₐ
      ((small e R).layers X q).inc (parts e l).1 ⊗ₐ (fixed e R).sheets.inc (parts e l).2
    refine bipro.ext_out fun s => ?_
    erw [← Mor.seq_assoc, R.incl_inc X p l s, am, IsoA.trans_hom, IsoA.tensor_hom,
      ← raₐ% tMap_seq, split_inc _ _ R (hp s) l,
      ← Mor.seq_assoc (bipro.incl ..), incl_split, Mor.seq_assoc, Mor.seq_assoc,
      ← tMap_seq, (small e R).incl_inc X q (parts e l).1 s]
    strings!
  · change _ = (split e X (R.leaf (ofLex l))).hom ≫ₐ
      ((small e R).layers X q).read (parts e l).1 ⊗ₐ (fixed e R).sheets.read (parts e l).2
    refine bipro.ext_out fun s => ?_
    erw [← Mor.seq_assoc, R.incl_read X p l s, Mor.seq_assoc, incl_split, ← raₐ% tMap_seq,
      split_read, ← Mor.seq_assoc (bipro.incl ..), incl_split, Mor.seq_assoc, Mor.seq_assoc,
      ← tMap_seq, (small e R).incl_read X q (parts e l).1 s]
    strings!

variable [Abel C] [TensorExact C]

lemma am_cut {Z : C} (U : Sb Z) :
    (am e f R Z).hom.push ((tRight R.slot).sub U) =
      (tRight (rest e R.pair)).sub ((tRight (small e R).slot).sub U) := by
  let i : AI (tRight R.slot)
      ((tRight (small e R).slot).seq (tRight (rest e R.pair))) :=
    ⟨am e f R, fun g => by
      change g ▷ₐ _ ≫ₐ _ = _ ≫ₐ g ▷ₐ _ ▷ₐ _
      unfold am
      strings⟩
  exact (i.push_sub U).trans ((tRight_exact _).seq_sub _ U)

public theorem available : Available := by
  constructor
  intro C _ _ _ I J K S _ _ _ _ X e f p q hp
  constructor
  · intro M _ W hw Y D j
    exact has_inl hw X D hp j
  · intro M _ W hw Y D k
    exact has_inr hw X D hp k
  · intro _ _ _ L _ _ hl hr R hR l U
    refine ((link e f R X hp).cut (toLex l) _).trans ?_
    erw [am_cut]
    exact Layers.cut_reindex_prod (tensorBi_exact C) ((small e R).layers X q)
      (fixed e R).sheets (parts e) (mono_parts e hl hr)
      ((fixed e R).valid_sheets (fun k => hR (e (.inr k)))) (toLex l) _

end OAI.NumberTheory.Langlands.Recording.Spectator
