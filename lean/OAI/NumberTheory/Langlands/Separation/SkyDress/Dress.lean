module

public import OAI.NumberTheory.Langlands.Separation.SkyDress.Turn
public import OAI.NumberTheory.Langlands.ArrayScale
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Dressing the array

Put word arrays into actual tensor slots. Word-indexed copies decomposition
with explicit projection formula, and matrix action in terms of that. The
dressing operation commutes with last-slot repetition, adjacent slot swaps
(by actual tensor braiding), and rational matrix actions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.SkyDress

open CategoryTheory.Langlands

open scoped Ac IsoA

open bipro

variable {C : Ac} [Tensor C] {L n : ℕ}

/-- Slot for the summand Y. -/
abbrev slot (L : ℕ) (Y : C) := copies (Bits L) Y

/-- n slots with auxiliary X. -/
abbrev lot (L : ℕ) (Y X : C) (n : ℕ) := slots (slot L Y) n X

/-- Split off copies. -/
def delta (L : ℕ) (Y X : C) :
    (n : ℕ) → IsoA (lot L Y X n) (copies (Words L n) (slots Y n X))
  | 0 => (singleton (fun _ : Words L 0 => X) default).symm
  | n+1 =>
      (tLeft (lot L Y X n)).copiesIso _ Y ≫ᵢₐ
      bipro.iso (fun _ =>
        delta L Y X n ⊗ᵢₐ .refl Y ≫ᵢₐ (tRight Y).copiesIso _ (slots Y n X)) ≫ᵢₐ
      copies.packProd _ (peel L n)

/-- Actual projection at a word. -/
def atWord (Y X : C) (x : Words L n) : Mor (lot L Y X n) (slots Y n X) :=
  (delta L Y X n).hom ≫ₐ proj _ x

theorem atWord_zero (Y X : C) (x : Words L 0) : atWord Y X x = aid X := by
  rw [atWord, delta, Subsingleton.elim x default]
  exact incl_proj (fun _ : Words L 0 => X) default

theorem atWord_succ (Y X : C) (a : Bits L) (x : Words L n) :
    atWord Y X ((peel L n).symm (a,x)) = atWord Y X x ⊗ₐ proj (fun _ => Y) a := by
  unfold atWord
  simp only [delta, IsoA.trans_hom, iso_hom, IsoA.tensor_hom, IsoA.refl_hom, Mor.seq_assoc]
  erw [copies.packProd_proj, ← Mor.seq_assoc (bipro.map _), map_proj]
  simp only [Mor.seq_assoc]
  erw [AF.copiesIso_proj, ← Mor.seq_assoc, AF.copiesIso_proj]
  simp only [tLeft, tRight, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

theorem Turn.atWord_nat (t : Turn n) (Y X : C) (x : Words L n) :
    (t.braid (slot L Y) X).hom ≫ₐ atWord Y X (t.word L x) =
      atWord Y X x ≫ₐ (t.braid Y X).hom := by
  induction t with
  | near n =>
    obtain ⟨⟨a,x⟩,rfl⟩ := (peel L _).symm.surjective x
    obtain ⟨⟨b,x⟩,rfl⟩ := (peel L _).symm.surjective x
    rw [word_near]
    simp only [atWord_succ]
    exact (exchange_nat ..).symm
  | @far n t ih =>
    obtain ⟨⟨a,x⟩,rfl⟩ := (peel L _).symm.surjective x
    rw [word_far, atWord_succ, atWord_succ]
    simp only [braid, IsoA.tensor_hom, IsoA.refl_hom, tMap_seq_tMap, ih,
      Mor.aid_seq, Mor.seq_aid]

theorem Turn.delta_nat (t : Turn n) (L : ℕ) (Y X : C) :
    (t.braid (slot L Y) X).hom ≫ₐ (delta L Y X n).hom =
      (delta L Y X n).hom ≫ₐ bipro.map (fun _ => (t.braid Y X).hom) ≫ₐ
      (copies.reindex _ (t.word L)).hom := by
  apply ext_in
  intro w
  obtain ⟨x,rfl⟩ := (t.word L).surjective w
  simp only [Mor.seq_assoc, copies.reindex, reindex_hom_proj]
  rw [map_proj, ← Mor.seq_assoc (delta _ _ _ _).hom]
  exact t.atWord_nat ..

/-- Matrix action on the copy indices as split by delta. -/
def gate [QLinear C] (Y X : C) (g : MatIso (Words L n) (Words L n)) :
    IsoA (lot L Y X n) (lot L Y X n) :=
  delta L Y X n ≫ᵢₐ g.iso _ ≫ᵢₐ (delta L Y X n).symm

variable [Abel C] {X : C}

/-- Dressing: pad by n summands Y, then undo splitting. -/
def dress (Y : C) (U : Sb (copies (Words L n) X)) : Sb (lot L Y X n) :=
  (delta L Y X n).inv.push ((slots Y n).arraySb U)

theorem delta_dress (Y : C) (U : Sb (copies (Words L n) X)) :
    (delta L Y X n).hom.push (dress Y U) = (slots Y n).arraySb U := by
  rw [dress, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]

theorem dress_gate [QLinear C] (Y : C) (U : Sb (copies (Words L n) X)) (g) :
    dress Y (MatIso.onCut g U) = (gate Y X g).hom.push (dress Y U) := by
  rw [gate, IsoA.trans_hom, IsoA.trans_hom, Mor.seq_push, delta_dress, Mor.seq_push,
    dress, AF.arraySb_onCut]
  rfl

omit [Tensor C] in
private theorem natural_arraySb {I : Type} [Finite I] {F G : AF C C} (e : AI F G)
    (U : Sb (copies I X)) :
    (bipro.map (fun _ => (e.app X).hom)).push (F.arraySb U) = G.arraySb U := by
  have h : (F.copiesIso I X).hom ≫ₐ bipro.map (fun _ => (e.app X).hom) =
      (e.app _).hom ≫ₐ (G.copiesIso I X).hom := by
    apply ext_in
    intro i
    rw [Mor.seq_assoc, map_proj, ← Mor.seq_assoc, AF.copiesIso_proj,
      e.natural, Mor.seq_assoc, AF.copiesIso_proj]
  rw [AF.arraySb, AF.arraySb, ← Mor.seq_push, h, Mor.seq_push, e.push_sub]

theorem dress_turn (Y : C) (U : Sb (copies (Words L n) X)) (t : Turn n) :
    dress Y (U.reindex (t.word L)) = (t.braid (slot L Y) X).hom.push (dress Y U) := by
  apply (delta L Y X n).hom_monic.push_injective
  rw [delta_dress, ← Mor.seq_push, t.delta_nat, Mor.seq_push, delta_dress,
    Mor.seq_push, AF.arraySb_reindex]
  let e : AI (slots Y n) (slots Y n) := ⟨t.braid Y, t.braid_nat Y⟩
  change _ = Mor.push _ ((bipro.map (fun _ => (e.app X).hom)).push _)
  rw [natural_arraySb]
  rfl

variable {I : Type} [Finite I]

omit [Tensor C] in
private theorem seq_arraySb (F G : AF C C) (h : G.Exact) (U : Sb (copies I X)) :
    (F.seq G).arraySb U = G.arraySb (F.arraySb U) := by
  have e : ((F.seq G).copiesIso I X).hom =
      G.map (F.copiesIso I X).hom ≫ₐ (G.copiesIso I (F X)).hom := by
    apply ext_in
    intro i
    erw
      [AF.copiesIso_proj, Mor.seq_assoc, AF.copiesIso_proj, ← AF.map_seq, AF.copiesIso_proj]
    rfl
  rw [AF.arraySb, AF.arraySb, AF.arraySb, e, Mor.seq_push, h.rightExact.seq_sub,
    G.sub_push_of_monic (IsoA.hom_monic _)]

private theorem delta_left (U : Sb X) (Y : C) :
    ((tLeft X).copiesIso I Y).hom.push (U.tensor ⊤) =
      Sb.prodPi (fun _ => (tRight Y).sub U) := by
  have h : U.incl ▷ₐ (copies I Y) ≫ₐ ((tLeft X).copiesIso I Y).hom =
      ((tLeft U.obj).copiesIso I Y).hom ≫ₐ bipro.map (fun _ => U.incl ▷ₐ Y) := by
    apply ext_in
    intro i
    erw [Mor.seq_assoc, AF.copiesIso_proj, Mor.seq_assoc, map_proj]
    erw [← Mor.seq_assoc (IsoA.hom _), AF.copiesIso_proj]
    simp only [tLeft, wl_seq_wr, wr_seq_wl]
  rw [Sb.tensor_top]
  change Mor.push _ (U.incl ▷ₐ _).range = _
  rw [← Mor.range_seq, h, (IsoA.hom_epic _).range_seq, range_map]
  rfl

private theorem delta_both (Y : C) (U : Sb (lot L Y X n)) :
    (delta L Y X (n+1)).hom.push (U.tensor ⊤) =
      ((tRight Y).arraySb ((delta L Y X n).hom.push U)).tile (peel L n) := by
  have h :
      ((delta L Y X n).hom ▷ₐ Y ≫ₐ ((tRight Y).copiesIso _ (slots Y n X)).hom).push
        ((tRight Y).sub U) =
      (tRight Y).arraySb ((delta L Y X n).hom.push U) := by
    rw [Mor.seq_push, AF.arraySb, AF.sub_push_of_monic _ (IsoA.hom_monic _)]
    rfl
  erw [delta, IsoA.trans_hom, Mor.seq_push, delta_left,
    IsoA.trans_hom, Mor.seq_push, iso_hom, push_prodPi]
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, h]
  rfl

theorem dress_tile [TensorExact C] (Y : C) (U : Sb (copies (Words L n) X)) :
    dress Y (U.tile (peel L n)) = (dress Y U).tensor ⊤ := by
  apply (delta L Y X (n+1)).hom_monic.push_injective
  rw [delta_dress, AF.arraySb_tile, delta_both, delta_dress,
    ← seq_arraySb _ _ (tRight_exact _)]
  rfl

variable [Measured C] [TensorMeasured C]

theorem scales (Y : C) : (tRight Y).Scales (len C Y) :=
  ⟨tRight_exact _, fun X => (len_tObj X Y).trans (mul_comm ..), (len C).nonneg _⟩

theorem slots_scales (Y : C) (n : ℕ) : (slots Y n).Scales (len C Y ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact AF.scales_id C
  | succ n ih =>
    rw [pow_succ]
    exact ih.seq (scales Y)

def dressHom (L : ℕ) (Y X : C) (n : ℕ) :
    RankHom (Sb (copies (Words L n) X)) (Sb (lot L Y X n)) :=
  (delta L Y X n).symm.rankHom.comp ((slots_scales Y n).arrayHom _ _)

theorem dressHom_apply (Y : C) (U : Sb (copies (Words L n) X)) :
    dressHom L Y X n U = dress Y U := rfl

end OAI.NumberTheory.Langlands.Separation.SkyDress
