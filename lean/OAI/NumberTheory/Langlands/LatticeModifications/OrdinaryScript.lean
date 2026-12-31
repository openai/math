module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.NumberTheory.Langlands.LatticeModifications.AgendaDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Bind
public import Mathlib.Data.Finset.Lattice.Fold
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Script of ordinary coefficient choices

We use a strong ambient library and a predicate system on the wires.
The script entries are cuts on this library (dual viewpoint). On a one-slot
word, compatibility with a subword means containment in the cut of that
subword, whiskered by the ambient of the complementary word.
Multi-slot words are assembled automatically: the largest choice consistent
with all proper subwords. We verify
* consistency, a binary rule,
* independent assembly over disjoint slots (no relations across factors),
  including the corresponding rank identity at horizontal rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {K : Ac.{0}} [Tensor K]

namespace Book
variable {α : Type} [DecidableEq α] (b : Book K α)
variable (S : WireSys K)
variable {A B C : Finset α}

/-- Extend a cut to larger ambient. -/
def spanCut (C : Finset α) (p : S.pred (b.v A)) : S.pred (b.v C) :=
  S.map (b.mul A (C \ A) C) (S.ten.cyl (b.v (C \ A)) p)


private theorem cat_sdiff' (h : A ⊆ B) : CatWords A (B \ A) B :=
  ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h⟩

lemma spanCut_eq (h : CatWords A B C) (p : S.pred (b.v A)) :
    b.spanCut S C p = S.map (b.mul A B C) (S.ten.cyl (b.v B) p) := by
  have h' : C \ A = B := deg_injective (add_left_cancel
    ((cat_sdiff' h.left).add.trans h.add.symm))
  rw [spanCut, h']

variable {b} (hb : ∀ W, b.Strong W)

private theorem cyl_nat' {X Y Z : K} {g : Mor Y Z} (h : g.IsIso)
    (p : S.pred X) :
    S.map (X ◁ₐ g) (S.ten.cyl Y p) = S.ten.cyl Z p := by
  refine le_antisymm (S.ten.cyl_nat ..) ?_
  have l := S.map_mono (X ◁ₐ g) (S.ten.cyl_nat h.iso.inv p)
  rw [← S.map_seq, ← tMap_seq, show h.iso.inv ≫ₐ g = aid _ from h.iso.inv_hom] at l
  simpa using l

include hb

lemma spanCut_refl (p : S.pred (b.v A)) :
    b.spanCut S A p = p := by
  rw [spanCut, (show A \ A = ∅ by simp), ← cyl_nat' S (hb A).unit_iso,
    ← S.map_seq, (hb A).runit Finset.Subset.rfl, S.ten.cyl_unit]

lemma spanCut_spanCut (h : A ⊆ B) (k : B ⊆ C) (p : S.pred (b.v A)) :
    b.spanCut S C (b.spanCut S B p) = b.spanCut S C p := by
  have l := cat_sdiff' (h.trans k)
  have j : CatWords (B \ A) (C \ B) (C \ A) := by
    apply deg_cat
    apply add_left_cancel (a := deg A)
    rw [← add_assoc, (cat_sdiff' h).add, (cat_sdiff' k).add, l.add]

  rw [spanCut, spanCut, spanCut, S.ten.cyl_map, ← S.map_seq,
    (hb C).assoc (cat_sdiff' h) (cat_sdiff' k) j l Finset.Subset.rfl,
    S.map_seq, S.map_seq, S.ten.cyl_assoc,
    cyl_nat' S ((hb C).mul_iso j l.right)]

lemma spanCut_top (h : A ⊆ B) :
    b.spanCut S B (⊤ : S.pred (b.v A)) = ⊤ := by
  rw [spanCut, S.ten.cyl_top]
  exact (S.iso ((hb B).mul_iso (cat_sdiff' h) Finset.Subset.rfl).iso).map_top

lemma spanCut_inf (h : A ⊆ B) (p q : S.pred (b.v A)) :
    b.spanCut S B (p ⊓ q) = b.spanCut S B p ⊓ b.spanCut S B q := by
  rw [spanCut, S.ten.cyl_inf]
  exact (S.iso ((hb B).mul_iso (cat_sdiff' h) Finset.Subset.rfl).iso).map_inf _ _

omit hb in
lemma spanCut_mono (b : Book K α) (B : Finset α) :
    Monotone (@spanCut K _ α _ b S A B) := by
  intro p q hpq
  apply S.map_mono
  rw [← inf_eq_left, ← S.ten.cyl_inf, inf_of_le_left hpq]

lemma spanCut_inf_eq (h : CatWords A B C) (p : S.pred (b.v A)) (q : S.pred (b.v B)) :
    b.spanCut S C p ⊓ b.spanCut S C q =
      S.map (b.mul A B C) (S.ten.rect p q) := by
  rw [spanCut_eq _ _ h, spanCut_eq _ _ h.symm, (hb C).braid h.symm Finset.Subset.rfl,
    S.map_seq]
  exact ((S.iso ((hb C).mul_iso h Finset.Subset.rfl).iso).map_inf _ _).symm


end Book

namespace Ordinary

/-- Nonempty, single-slot word. -/
def Single (w : Sigils) : Prop := w.forget.slots.card = 1

open Classical

variable (b : Book K Sigil) (S : WireSys K)

def bound (w : Sigils) (x : ∀ a, S.pred (b.v a)) : S.pred (b.v w) :=
  (w.powerset.erase w).inf fun a => b.spanCut S w (x a)

lemma le_bound {w : Sigils} {x : ∀ a, S.pred (b.v a)} {p : S.pred (b.v w)} :
    p ≤ bound b S w x ↔ ∀ a, a ⊂ w → p ≤ b.spanCut S w (x a) := by
  rw [bound, Finset.le_inf_iff]
  refine forall_congr' fun a => imp_congr ?_ .rfl
  rw [Finset.mem_erase, Finset.mem_powerset, and_comm]
  exact lt_iff_le_and_ne.symm

lemma bound_empty (x : ∀ a, S.pred (b.v a)) :
    bound b S ∅ x = ⊤ := by simp [bound]

lemma not_single_empty : ¬ Single ∅ := by
  simp [Single, Sigils.forget, Badges.slots]

/-- The arithmetic script. -/
def script : Script where
  entry w := S.pred (b.v w)
  inh _ := ⟨⊤⟩
  tie w p x := if Single w then p ⊓ bound b S w x else bound b S w x
  localize {w x y} _ h := by
    have e : bound b S w x = bound b S w y := by
      refine Finset.inf_congr rfl fun a ha => ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ha
      rw [h a (lt_of_le_of_ne (Finset.mem_powerset.mp hmem) hne)]
    simp [e]
  twice _ _ _ := by split <;> simp_all
  empty_unique _ _ _ _ := by simp [not_single_empty, bound_empty]


def On (W : Sigils) (x : ∀ a, S.pred (b.v a)) : Prop :=
  Script.Plan.On (S := script b S) x W

namespace On

variable {b S} (hb : ∀ W, b.Strong W) {W : Sigils} {x : ∀ a, S.pred (b.v a)}
variable (h : On b S W x) {A B : Sigils}

include h

lemma le_bound (hA : A ⊆ W) : x A ≤ bound b S A x := by
  rw [← h _ hA]
  unfold script
  dsimp
  split
  · exact inf_le_right
  · exact le_rfl

lemma eq_bound (hA : A ⊆ W) (h' : ¬ Single A) : x A = bound b S A x := by
  rw [← h _ hA]
  exact ite_eq_right h'

lemma empty : x ∅ = ⊤ :=
  (h.eq_bound (Finset.empty_subset W) not_single_empty).trans (bound_empty ..)

include hb

lemma span (hAB : A ⊆ B) (hB : B ⊆ W) : x B ≤ b.spanCut S B (x A) := by
  rcases eq_or_ne A B with rfl | hne
  · exact (Book.spanCut_refl S hb _).ge
  exact (Ordinary.le_bound ..).mp (h.le_bound hB) _ (lt_of_le_of_ne hAB hne)


/-- Characterization by all single-slot subwords. -/
lemma le_span (hA : A ⊆ W) (hAB : A ⊆ B) (p : S.pred (b.v B))
    (hp : ∀ C, C ⊆ A → Single C → p ≤ b.spanCut S B (x C)) :
    p ≤ b.spanCut S B (x A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hs : Single A
    · exact hp A Finset.Subset.rfl hs
    rw [h.eq_bound hA hs, bound, Finset.apply_inf_eq_inf_comp _
      (Book.spanCut_inf S hb hAB) (Book.spanCut_top S hb hAB)]
    apply Finset.le_inf
    intro C hC
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hC
    have hc := Finset.mem_powerset.mp hmem
    rw [Function.comp_apply, Book.spanCut_spanCut S hb hc hAB]
    exact ih C (lt_of_le_of_ne hc hne) (hc.trans hA) (hc.trans hAB)
      (fun _ hD => hp _ (hD.trans hc))

lemma le_single (hA : A ⊆ W) (p : S.pred (b.v A))
    (hp : ∀ B, B ⊆ A → Single B → p ≤ b.spanCut S A (x B)) :
    p ≤ x A := by
  simpa only [Book.spanCut_refl S hb] using h.le_span hb hA Finset.Subset.rfl p hp


omit hb h in
private lemma slot {C : Sigils} {c : Sigil} (hc : c ∈ C) :
    c.1.slot ∈ C.forget.slots :=
  Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hc)

omit hb h in
private lemma contained {C D : Sigils} (e : CatWords A B C)
    (sep : Disjoint A.forget.slots B.forget.slots) (hd : D ⊆ C)
    (hs : Single D) :
    D ⊆ A ∨ D ⊆ B := by
  by_contra! hn
  obtain ⟨c, hc, na⟩ := Finset.not_subset.mp hn.1
  obtain ⟨d, hd', nb⟩ := Finset.not_subset.mp hn.2
  have sb : c ∈ B := (Finset.mem_union.mp (e.eq.symm ▸ hd hc)).resolve_left na
  have sa : d ∈ A := (Finset.mem_union.mp (e.eq.symm ▸ hd hd')).resolve_right nb
  have same := Finset.card_le_one.mp hs.le _ (slot hd') _ (slot hc)
  exact Finset.disjoint_left.mp sep (slot sa) (same.symm ▸ slot sb)


lemma assemble {C : Sigils} (e : CatWords A B C)
    (sep : Disjoint A.forget.slots B.forget.slots) (hc : C ⊆ W) :
    x C = S.map (b.mul A B C) (S.ten.rect (x A) (x B)) := by
  rw [← Book.spanCut_inf_eq S hb e]
  refine le_antisymm (le_inf (h.span hb e.left hc) (h.span hb e.right hc)) ?_
  apply h.le_single hb hc
  intro D hd hs
  rcases contained e sep hd hs with ha|hb'
  · rw [← Book.spanCut_spanCut S hb ha e.left]
    exact inf_le_left.trans ((Book.spanCut_mono S b _) (h.span hb ha (e.left.trans hc)))
  · rw [← Book.spanCut_spanCut S hb hb' e.right]
    exact inf_le_right.trans ((Book.spanCut_mono S b _) (h.span hb hb' (e.right.trans hc)))

lemma rk_assemble [S.Independent] {C : Sigils} (e : CatWords A B C)
    (sep : Disjoint A.forget.slots B.forget.slots) (hc : C ⊆ W) :
    rk (x C) = rk (x A) * rk (x B) := by
  rw [h.assemble hb e sep hc]
  rw [← S.rk_rect]
  exact (show ∀ {X Y : K} (i : IsoA X Y) (p : S.pred X), rk (S.map i.hom p) = rk p from
    fun {X Y} i p ↦ by
      have q := S.len.add i.hom p
      rw [S.pre_hom_bot, inf_bot_eq, S.len.bot, zero_add] at q
      exact q.symm)
    ((hb W).mul_iso e hc).iso _


end On

variable {S} {T : WireSys K}

lemma emb_spanCut (f : S.Emb T) {A C : Sigils} (p : S.pred (b.v A)) :
    f (b.spanCut S C p) = b.spanCut T C (f p) := by
  rw [Book.spanCut, Book.spanCut, f.app_map, f.app_cyl]

lemma emb_bound (f : S.Emb T) (w : Sigils) (x : ∀ a, S.pred (b.v a)) :
    f (bound b S w x) = bound b T w (fun a => f (x a)) := by
  rw [bound, Finset.apply_inf_eq_inf_comp _ f.app_inf f.app_top]
  simp only [Function.comp_def, emb_spanCut]
  rfl

lemma emb_tie (f : S.Emb T) (w : Sigils) (p : S.pred (b.v w)) (x : ∀ a, S.pred (b.v a)) :
    f ((script b S).tie w p x) =
      (script b T).tie w (f p) (fun a => f (x a)) := by
  by_cases h : Single w <;> simp [script, h, f.app_inf, emb_bound]

end Ordinary

namespace Book

open Classical

variable {α : Type} (b : Book K α)

/-- Reverse an ambient isomorphism and take the opposite. -/
def reverse {X Y : K} (f : Mor X Y) : Mor X.op Y.op :=
  if h : f.IsIso then h.iso.inv.op else 0

/-- Ambient library with opposite orientation. -/
def op : Book K.op α where
  v A := (b.v A).op
  unit := reverse b.unit
  mul A B C := reverse (b.mul A B C)

variable [DecidableEq α] {b} {W A B C : Finset α}

namespace Strong

variable (h : b.Strong W)

lemma op_mul (e : CatWords A B C) (hc : C ⊆ W) :
    b.op.mul A B C = (h.mul_iso e hc).iso.inv.op :=
  dite_eq_left (h.mul_iso e hc)

lemma op_unit : b.op.unit = h.unit_iso.iso.inv.op :=
  dite_eq_left h.unit_iso

include h

theorem op : b.op.Strong W where
  unit_iso := by
    rw [h.op_unit]
    exact (h.unit_iso.iso.symm.op).hom_isIso
  mul_iso e hc := by
    rw [h.op_mul e hc]
    exact (h.mul_iso e hc).iso.symm.op.hom_isIso
  braid e hc := by
    rw [h.op_mul e hc, h.op_mul e.symm hc]
    have eq : (h.mul_iso e hc).iso =
        (tBraid ..).trans (h.mul_iso e.symm hc).iso :=
      IsoA.ext (h.braid e hc)
    exact congrArg IsoA.inv eq

  lunit {A} hc := by
    have e : CatWords ∅ A A := ⟨by simp, by simp⟩
    rw [h.op_unit, h.op_mul e hc]
    have eq : (h.unit_iso.iso.tensor (.refl _)).trans (h.mul_iso e hc).iso = tLUnit _ :=
      IsoA.ext (h.lunit hc)
    exact congrArg IsoA.inv eq
  runit {A} hc := by
    have e : CatWords A ∅ A := ⟨by simp, by simp⟩
    rw [h.op_unit, h.op_mul e hc]
    have eq : ((IsoA.refl _).tensor h.unit_iso.iso).trans (h.mul_iso e hc).iso = tRUnit _ :=
      IsoA.ext (h.runit hc)
    exact congrArg IsoA.inv eq
  assoc ab dc bc ae hh := by
    have hd := dc.left.trans hh
    have he := ae.right.trans hh
    rw [h.op_mul ab hd, h.op_mul dc hh, h.op_mul bc he, h.op_mul ae hh]
    have eq : ((h.mul_iso ab hd).iso.tensor (.refl _)).trans (h.mul_iso dc hh).iso =
        (tAssoc ..).trans (((IsoA.refl _).tensor (h.mul_iso bc he).iso).trans
          (h.mul_iso ae hh).iso) :=
      IsoA.ext (h.assoc ab dc bc ae hh)
    exact congrArg IsoA.inv eq

end Strong
end Book
end OAI.NumberTheory.Langlands.LatticeModifications

