module

public import OAI.NumberTheory.Langlands.TriCat.CuffAPI
public import OAI.NumberTheory.Langlands.PriceDefs
import OAI.NumberTheory.Langlands.PriceSector

/-!
# Cuffs and phase inheritance

The right vertex of a cuff inherits every phase bound on the left.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory

variable {C : TriCat.{0}} {X Y Z W : C} {P : Cuts C} {a b : ℝ}
    {p d : X ⟶ X} {q : X ⟶ Y}

lemma ext.cuff_high (h : C.ext Y X Z) (k : C.ext Z X Y)
    (hx : P.High a X) : P.High a Y := by
  obtain ⟨y, _, hy, _⟩ := P.bounded Y
  obtain ⟨z, _, hz, _⟩ := P.bounded Z
  have aux (n : ℕ) (r : ℝ) (hr : r ≤ a) (hn : r ≤ min y z + n) :
      P.High r Y ∧ P.High r Z := by
    induction n generalizing r with
    | zero =>
      simp only [Nat.cast_zero, add_zero, le_min_iff] at hn
      exact ⟨P.high_mono hy hn.1, P.high_mono hz hn.2⟩
    | succ n ih =>
      rw [Nat.cast_succ] at hn
      obtain ⟨i, j⟩ := ih (r - 1) (by linarith) (by linarith)
      have hx' := P.high_mono hx hr
      exact ⟨P.high_right k hx' j (by linarith), P.high_right h hx' i (by linarith)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (a - min y z)
  exact (aux n a le_rfl (by linarith)).1

lemma ext.cuff_low (h : C.ext Y X Z) (k : C.ext Z X Y)
    (hx : P.Low a X) : P.Low a Y := by
  obtain ⟨_, y, _, hy⟩ := P.bounded Y
  obtain ⟨_, z, _, hz⟩ := P.bounded Z
  have aux (n : ℕ) (r : ℝ) (hr : a ≤ r) (hn : max y z - n ≤ r) :
      P.Low r Y ∧ P.Low r Z := by
    induction n generalizing r with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, max_le_iff] at hn
      exact ⟨P.low_mono hy hn.1, P.low_mono hz hn.2⟩
    | succ n ih =>
      rw [Nat.cast_succ] at hn
      obtain ⟨i, j⟩ := ih (r + 1) (by linarith) (by linarith)
      have hx' := P.low_mono hx hr
      exact ⟨P.low_left h hx' j le_rfl, P.low_left k hx' i le_rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max y z - a)
  exact (aux n a le_rfl (by linarith)).1

lemma ext.cuff_ioc (h : C.ext Y X Z) (k : C.ext Z X Y)
    (hx : P.Ioc a b X) : P.Ioc a b Y :=
  ⟨h.cuff_high k hx.1, h.cuff_low k hx.2⟩

namespace CuffChain

lemma high (h : CuffChain q) (hx : P.High a X) : P.High a Y := by
  induction h with
  | single g =>
    obtain ⟨_, _, _, _, _, _, i, j, _, _⟩ := g
    exact i.ext.cuff_high j.ext hx
  | comp _ _ i j => exact j (i hx)

lemma low (h : CuffChain q) (hx : P.Low a X) : P.Low a Y := by
  induction h with
  | single g =>
    obtain ⟨_, _, _, _, _, _, i, j, _, _⟩ := g
    exact i.ext.cuff_low j.ext hx
  | comp _ _ i j => exact j (i hx)

lemma ge (h : CuffChain q) (hx : P.Ge a X) : P.Ge a Y := by
  intro r hr
  exact h.high (hx hr)

lemma ioc (h : CuffChain q) (hx : P.Ioc a b X) : P.Ioc a b Y :=
  ⟨h.high hx.1, h.low hx.2⟩

lemma icc (h : CuffChain q) (hx : P.Icc a b X) : P.Icc a b Y :=
  ⟨h.ge hx.1, h.low hx.2⟩

lemma cancel (h : CuffChain q) (hx : P.High a X) (hw : P.Low (a + 1) W)
    {i j : Y ⟶ W} (e : q ≫ i = q ≫ j) : i = j := by
  induction h with
  | single g =>
    obtain ⟨_, _, _, _, _, _, k, l, _, _⟩ := g
    exact P.desc_ext l (l.ext.cuff_high k.ext hx) hw e
  | comp k _ h l =>
    rw [Category.assoc, Category.assoc] at e
    exact l (k.high hx) (h hx e)

end CuffChain

lemma Cuff.desc (h : Cuff p q) (hx : P.High a X) (hw : P.Low (a + 1) W)
    {f : X ⟶ W} (hf : p ≫ f = 0) : ∃ g : Y ⟶ W, q ≫ g = f := by
  obtain ⟨_, _, _, _, _, k, l, rfl, _⟩ := h
  rw [Category.assoc] at hf
  exact l.desc (P.desc_ext k (k.ext.cuff_high l.ext hx) hw (hf.trans (by simp)))

lemma tri.cuff_high_fiber {u : X ⟶ Y} {f : Y ⟶ Z} {g : W ⟶ Y}
    (t : C.tri g f) (h : CuffChain (u ≫ f)) (hx : P.High a X) (hy : P.High a Y) :
    P.High a W := by
  obtain ⟨_, v, k⟩ := C.cone f
  apply (P.high_susp (t.susp k)).mp
  apply P.high_of_orth
  intro B hb i
  apply P.desc_ext k hy hb
  apply h.cancel hx hb
  simp [← Category.assoc f, k.comp]

lemma CuffChain.isIso {P : Price C} {u : X ⟶ Y} {f : Y ⟶ Z}
    (h : CuffChain (u ≫ f)) (hx : P.Ioc a (a + 1) X) (hy : P.Ioc a (a + 1) Y)
    (hz : P.Z Y = P.Z Z) : IsIso f := by
  obtain ⟨W, g, t⟩ := C.fiber f
  have hw : P.Ioc a (a + 1) W :=
    ⟨t.cuff_high_fiber h hx.1 hy.1, P.low_left t.ext hy.2 (h.low hx.2) (by linarith)⟩
  apply t.iso₂
  by_contra hn
  obtain ⟨_, _, pos, _⟩ := P.sector_le le_rfl hw hn
  rw [P.add t.ext] at hz
  have h0 : P.Z W = 0 := add_eq_right.mp hz
  simp [h0] at pos

lemma Cuff.desc_iso {P : Price C} (h : Cuff p q) {f : X ⟶ Z} (k : CuffChain f)
    (hx : P.Ioc a (a + 1) X) (hz : P.Z Y = P.Z Z) (hf : p ≫ f = 0) :
    ∃ i : Y ≅ Z, q ≫ i.hom = f := by
  obtain ⟨g, rfl⟩ := h.desc hx.1 (k.low hx.2) hf
  have := k.isIso hx (h.chain.ioc hx) hz
  exact ⟨asIso g, rfl⟩

lemma Cuff.iso_mate (h : Cuff p q) {f : X ⟶ Z} (k : Cuff p f)
    (hx : P.Ioc a (a + 1) X) : ∃ i : Y ≅ Z, q ≫ i.hom = f := by
  obtain ⟨g, hg⟩ := h.desc hx.1 (k.chain.low hx.2) k.pq
  obtain ⟨l, hl⟩ := k.desc hx.1 (h.chain.low hx.2) h.pq
  refine ⟨⟨g, l, h.chain.cancel hx.1 (h.chain.low hx.2) ?_,
    k.chain.cancel hx.1 (k.chain.low hx.2) ?_⟩, hg⟩ <;>
    simp [← Category.assoc, hg, hl]

end OAI.NumberTheory.Langlands.TriCat
