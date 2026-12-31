module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Pier construction

At a fixed current width and marker, change auxiliary rank and presentation
via a five-edge corridor. Four of the edges are blocks of exposed minted coin
insertions, the middle edge uses a raw active map made solely from comparing
ranks across a homogeneous packet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I J : Type} {M : Machine I} {i : I} {p q : Pkt (M.N i) Grade}
  {f : Mat (M.R i) (M.bench i).A p q}

theorem term_fuel (p : Pkt (M.N i) Grade) (j) :
    word (p.term j) ⊆ fuel M i p :=
  fun _ h => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩

theorem fuel_subset {A} (h : ∀ j, word (p.term j) ⊆ A) : fuel M i p ⊆ A := by
  intro _ h'
  obtain ⟨j,_,e⟩ := Finset.mem_biUnion.mp h'
  exact h j e

theorem Dial.in_fuel {A X} (a : Dial M i p A X) (j : J) :
    A j ⊆ fuel M i p := a.wd j ▸ term_fuel _ _

theorem HalfIso.wr (h : HalfIso M i f) (t) : HalfIso M i (f.wr t) := by
  obtain ⟨g,e⟩ := h
  exact ⟨g.wr t, e.imp (fun h => by rw [← Mat.wr_seq, h, Mat.wr_id])
    (fun h => by rw [← Mat.wr_seq, h, Mat.wr_id])⟩

theorem HalfIso.wl (h : HalfIso M i f) (t) : HalfIso M i (f.wl t) := by
  obtain ⟨g,e⟩ := h
  exact ⟨g.wl t, e.imp (fun h => by rw [← Mat.wl_seq, h, Mat.wl_id])
    (fun h => by rw [← Mat.wl_seq, h, Mat.wl_id])⟩

theorem Gild.wr (h : Gild M i f) (t : Pkt (M.N i) Grade)
    (ht : ∀ x, deg (word (t.term x)) = (t.term x).g)
    (d : Disjoint (fuel M i t) (fuel M i p ∪ fuel M i q)) : Gild M i (f.wr t) := by
  obtain ⟨A,B,D,X,a,b,v,mv,h⟩ := h
  have ea (j k) := (deg_union (d.symm.mono
    ((a.in_fuel j).trans Finset.subset_union_left) (term_fuel _ k))).symm
  have eb (j k) := (deg_union (d.symm.mono
    ((b.in_fuel j).trans Finset.subset_union_right) (term_fuel _ k))).symm
  exact ⟨fun jk => A jk.1 ∪ word (t.term jk.2), fun jk => B jk.1 ∪ word (t.term jk.2),
    _, _, _, _, _, (fun jk => mv jk.1), h.wr (Dial.basic ht) ea eb⟩

theorem Gild.wl (h : Gild M i f) (t : Pkt (M.N i) Grade)
    (ht : ∀ x, deg (word (t.term x)) = (t.term x).g)
    (d : Disjoint (fuel M i t) (fuel M i p ∪ fuel M i q)) : Gild M i (f.wl t) := by
  obtain ⟨A,B,D,X,a,b,v,mv,h⟩ := h
  have ea (j k) := (deg_union (d.mono (term_fuel _ j)
    ((a.in_fuel k).trans Finset.subset_union_left))).symm
  have eb (j k) := (deg_union (d.mono (term_fuel _ j)
    ((b.in_fuel k).trans Finset.subset_union_right))).symm
  exact ⟨fun jk => word (t.term jk.1) ∪ A jk.2, fun jk => word (t.term jk.1) ∪ B jk.2,
    _, _, _, _, _, (fun jk => mv jk.2), h.wl (Dial.basic ht) ea eb⟩

variable {r : (M.bench i).S.Region}

theorem gild_subset (hs : Spigot.Supply (M.bench i).rank)
    (hr : (M.bench i).S.Bank r)
    {A B X} (a : Dial M i p A X) (b : Dial M i q B X)
    (h : ∀ j : J, A j ⊆ B j) :
    ∃ f : Mat (M.R i) (M.bench i).A p q, Gild M i f ∧ Hands M i r f := by
  choose g mint supp using fun j => mint_bank hs hr (B j \ A j)
  have d (j) : deg (A j) + deg (B j \ A j) = deg (B j) := by
    rw [← deg_union Finset.sdiff_disjoint.symm, Finset.union_sdiff_of_subset (h j)]
  have ink := a.ink_paint b g d
  exact ⟨_, ⟨_, _, _, _, _, _, _, (fun j => mint _), ink.reindex a.idx.symm⟩, ink.supports supp⟩

def reroll (p : Pkt (M.N i) Grade) (A : p.idx → Tokens) : Pkt (M.N i) Grade :=
  ⟨p.idx, fun j => ⟨deg (A j), (p.term j).aux⟩⟩

def rerollDial (p : Pkt (M.N i) Grade) (A : p.idx → Tokens) :
    Dial M i (reroll p A) A (fun j => (p.term j).aux) :=
  ⟨.refl _, fun _ => ⟨rfl, .refl _⟩⟩

variable {A B : Tokens} {K : Kit} {x : Qty} {m : Marker}

theorem reroll_spec {E} (D : p.idx → Tokens)
    (h : ∀ j, K.Marked (D j) m ∧ (D j).width = x ∧ D j ⊆ E) :
    Decked M i (reroll p D) K x m ∧ heft M i (reroll p D) = heft M i p ∧
      fuel M i (reroll p D) ⊆ E := by
  have e (j) : word ((reroll p D).term j) = D j := word_of rfl
  refine ⟨fun j => ?_, rfl, fuel_subset (fun j => by rw [e]; exact (h j).2.2)⟩
  rw [e]
  exact ⟨rfl,(h j).1,(h j).2.1⟩

def Underlay (p q : Pkt (M.N i) Grade) (E : Tokens) (K : Kit) (m : Marker) (x : Qty) :=
  Decked M i q K x m ∧ heft M i q = heft M i p ∧ fuel M i q ⊆ fuel M i p ∪ E

theorem pier {y} (hs : Spigot.Supply (M.bench i).rank)
    (hr : (M.bench i).S.Bank r) (hp : Decked M i p K x m)
    (w : A.width = y) (z : B.width = -y) (d : Disjoint A B)
    (fresh : Disjoint (A ∪ B) (fuel M i p)) (bef : ∀ _ : p.idx, K.Before (A ∪ B) m.word) :
    ∃ c : Pier M i p,
      Underlay p c.high (A ∪ B) K m x ∧ Underlay p c.back (A ∪ B) K m y ∧
      (Gild M i c.rise ∧ Hands M i r c.rise) ∧ (Gild M i c.descend ∧ Hands M i r c.descend) ∧
      ∀ j, (c.back.term j).g = deg (A ∪ m.word) := by
  let H := fun j => word (p.term j) ∪ (A ∪ B)
  let D := fun _ : p.idx => A ∪ m.word
  have inc (j) : D j ⊆ H j := Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_right)
    ((hp j).2.1.subset.trans Finset.subset_union_left)
  obtain ⟨f,hf⟩ := gild_subset hs hr (Dial.basic (fun j => (hp j).1))
    (rerollDial p H) (fun _ => Finset.subset_union_left)
  obtain ⟨g,hg⟩ := gild_subset hs hr (rerollDial p D) (rerollDial p H) inc
  have sub (j) : H j ⊆ fuel M i p ∪ (A ∪ B) :=
    Finset.union_subset_union (term_fuel _ _) (Finset.Subset.refl _)
  refine ⟨⟨_,_,f,g⟩, reroll_spec H (fun j => ?_), reroll_spec D (fun j => ?_),
    hf,hg,fun _ => rfl⟩
  · refine ⟨(hp j).2.1.union (bef j), ?_, sub j⟩
    dsimp only [H]
    rw [Tokens.width_union (fresh.symm.mono_left (term_fuel _ j)),
      (hp j).2.2, Tokens.width_union d, w, z, add_neg_cancel, add_zero]
  · have b := (bef j).mono Finset.subset_union_left (Finset.Subset.refl _)
    refine ⟨b.marked, ?_, (inc j).trans (sub j)⟩
    dsimp only [D]
    rw [Tokens.width_union b.disjoint, m.width, w, add_zero]

theorem pierKit : PierKit where
  corridor hs h := by
    obtain ⟨l,hl,bl,rl,dl,gl⟩ := pier hs h.bank h.left h.width h.neg h.disj
      (h.fresh.mono_right Finset.subset_union_left) (fun _ => h.before)
    obtain ⟨r,hr,br,rr,dr,gr⟩ := pier hs h.bank h.right h.width h.neg h.disj
      (h.fresh.mono_right Finset.subset_union_right) (fun _ => h.before)
    obtain ⟨f,hf⟩ := Straight.compare h.bank gl gr
    exact ⟨⟨l,r,f⟩,⟨rl,dl,hl,bl⟩,⟨rr,dr,hr,br⟩,hf⟩
  wr t h ht d := Or.imp (Gild.wr · t ht d) (HalfIso.wr · t) h
  wl t h ht d := Or.imp (Gild.wl · t ht d) (HalfIso.wl · t) h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
