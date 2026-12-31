module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Chamber
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Palace

/-!
# Galleries

Gallery spaces starting from a fixed chamber and making successive
steps according to a given word. No reducedness needed for the
marker formulas.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k]

open Space

/-- Iterated projective line bundle, where at each step a section exists. -/
inductive Drum : Space k → ℕ → Prop
| pt : Drum (pt k) 0
| step {X d} (M : QC X) (rank : M.HasRank 2)
    (s : X ⟶ ProjB M) (hs : s ≫ Grass.π M 1 = 𝟙 _)
    (base : Drum X d) : Drum (ProjB M) (d+1)
| iso {X Y d} (e : Y ≅ X) (base : Drum X d) : Drum Y d

variable {X Y : Space k} {d d' : ℕ}

lemma Drum.palace (h : Drum X d) : Palace X d Set.univ := by
  induction h with
  | pt => exact .start _
  | step M rank _ _ _ ih => exact .step M rank ih 0 trivial
  | iso e _ ih => exact .iso e ih

lemma Drum.product (h : Drum X d) (g : Drum Y d') :
    Drum (X ×ₛ Y) (d+d') := by
  induction g with
  | pt => exact .iso (rightPt _) h
  | iso e _ ih => exact .iso (rightMap _ e) ih
  | @step Y d' M rank s hs _ ih =>
    let p := prod.map (𝟙 X) s ≫ (rightPB X M).hom
    have h : p ≫ Grass.π _ 1 = 𝟙 _ := by
      ext A x
      exact Prod.ext rfl (congrArg (fun f => Space.Hom.app f x.2) hs)
    exact .iso (rightPB X M) (.step _ (rank.pull prod.snd) p h ih)


lemma Drum.pi {I : Type} [Fintype I] {F : I → Space k} {d : I → ℕ}
    (h : ∀ i, Drum (F i) (d i)) : Drum (Space.pi F) (∑ i, d i) := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
      rw [Fintype.sum_empty]
      exact .iso (piNone F) .pt
    | inr hi =>
      obtain ⟨i⟩ := hi
      rw [Fintype.sum_eq_add_sum_subtype_ne d i]
      refine .iso (piSpot F i) ((h i).product (ih _ ?_ (fun j => h j.val) rfl))
      rw [← hn]
      exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)

variable {n : ℕ}

structure Visit (k : Type) [CommRing k] (n : ℕ) where
  B : Space k
  flag : B ⟶ Hall k n

def Visit.turn (v : Visit k n) (t : Turn n) : Visit k n where
  B := ProjB ((QC.pull v.flag).obj t.plane)
  flag := Grass.pullback _ _ _ ≫ t.turn

/-- Points in the next visit are equivalently a pair, a point in the current
visit together with a new flag agreeing everywhere except one subspace. -/
def Visit.turnPoints (v : Visit k n) (t : Turn n) (A : CommAlgCat.{0} k) :
    (v.turn t).B A ≃ {p : v.B A × Hall k n A // t.Agrees (v.flag.app p.1) p.2} :=
  Equiv.ofBijective (fun x => ⟨(x.base, (v.turn t).flag.app x), Turn.sit_agrees x.pt⟩) (by

    constructor
    · rintro ⟨x,p⟩ ⟨y,q⟩ h
      obtain ⟨rfl,e⟩ := Prod.mk.inj (congrArg Subtype.val h)
      have : p = q := Turn.sit_injective e
      subst q; rfl
    · rintro ⟨⟨x,y⟩,h⟩
      obtain ⟨p,hp⟩ := Turn.sit_surj h
      exact ⟨⟨x,p⟩, Subtype.ext (Prod.ext rfl hp)⟩)

lemma Visit.turn_drum (v : Visit k n) (t : Turn n) (h : Drum v.B d) :
    Drum (v.turn t).B (d+1) := by
  let s : v.B ⟶ ProjB ((QC.pull v.flag).obj t.plane) := {
    app := fun x => ⟨x, t.still (v.flag.app x)⟩
    naturality := fun φ x =>
      (Grass.map_eq_iff.mpr ⟨rfl, Turn.still_map φ (v.flag.naturality φ x).symm⟩).symm }
  exact .step _ (t.rank.pull v.flag) s rfl h

structure Gallery (k : Type) [CommRing k] (n : ℕ) where
  start : pt k ⟶ Hall k n
  turns : List (Turn n)

def Gallery.endVisit (g : Gallery k n) : Visit k n :=
  g.turns.foldl Visit.turn ⟨pt k, g.start⟩

lemma Gallery.drum (g : Gallery k n) : Drum g.endVisit.B g.turns.length := by
  suffices hh : ∀ l : List (Turn n), Drum
      (l.foldl Visit.turn ⟨pt k, g.start⟩).B l.length from hh g.turns
  intro l
  induction l using List.reverseRecOn with
  | nil => exact .pt
  | append_singleton l t ih =>
    rw [List.foldl_append, List.length_append]
    exact Visit.turn_drum _ _ ih

variable {E : Type} {w : List (Step n E)} {a : Mosaic w}

structure Parade (a : Mosaic w) (k : Type) [CommRing k] where
  legs : a.Block → Gallery k n
  length : ∀ b, (legs b).turns.length = FlagShape.dim b.val.wt

def Parade.B (p : Parade a k) : Space k := Space.pi fun b => (p.legs b).endVisit.B

def Parade.map (p : Parade a k) : p.B ⟶ a.velvet k :=
  Space.pi.lift fun b => Space.pi.π _ b ≫ (p.legs b).endVisit.flag ≫ Hall.peek a b

lemma Parade.drum (p : Parade a k) : Drum p.B a.dim :=
  Drum.pi (fun b => p.length b ▸ (p.legs b).drum)

namespace Bubble

open FlagShape

variable {m : ℕ} {u : Fin m → ℕ} (l : Level u (Fin n))

def low (t : Turn n) : Fin n := ⟨t.index, by have := t.bound; omega⟩
def high (t : Turn n) : Fin n := ⟨t.index+1, t.bound⟩
def flip (t : Turn n) := Equiv.swap (low t) (high t)

def inv (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => l.level ij.1 < l.level ij.2 ∧ p ij.2 < p ij.1

/-- Adjacent swaps sorting, exchanging an inversion at each step. -/
inductive Sorts : Equiv.Perm (Fin n) → List (Turn n) → Prop
  | done {p} (h : Monotone (l.level ∘ p.symm)) : Sorts p []
  | step {p ts} (t) (h : l.level (p.symm (high t)) < l.level (p.symm (low t)))
      (more : Sorts (p.trans (flip t)) ts) : Sorts p (t :: ts)

lemma flip_lt (t : Turn n) (i j) :
    flip t i < flip t j ↔
      ((i < j ∧ ¬ (i = low t ∧ j = high t)) ∨ (i = high t ∧ j = low t)) := by
  have e : (high t).val = (low t).val + 1 := rfl
  simp only [flip, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma inv_flip (p : Equiv.Perm (Fin n)) (t : Turn n)
    (h : l.level (p.symm (high t)) < l.level (p.symm (low t))) :
    (inv l (p.trans (flip t))).card + 1 = (inv l p).card := by
  let a := (p.symm (high t), p.symm (low t))
  have ha : a ∈ inv l p := by
    simpa [inv, a, h] using (show low t < high t from Nat.lt_succ_self _)
  have e : inv l (p.trans (flip t)) = (inv l p).erase a := by
    have eq (i j) : p i = j ↔ i = p.symm j := by symm; rw [← p.injective.eq_iff, p.apply_symm_apply]
    ext ⟨i,j⟩
    simp only [inv, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.trans_apply, flip_lt, eq, Finset.mem_erase,
      a, ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, ⟨h',hne⟩ | ⟨rfl,rfl⟩⟩
      · exact ⟨fun he => hne he.symm, hij, h'⟩
      · exact (hij.not_gt h).elim
    · rintro ⟨hne,hij,h'⟩
      exact ⟨hij, .inl ⟨h', fun he => hne he.symm⟩⟩
  rw [e, Finset.card_erase_add_one ha]

lemma turns_length (p : Equiv.Perm (Fin n)) (ts) (h : Sorts l p ts) :
    ts.length = (inv l p).card := by
  induction h with
  | @done p h =>
    have e : inv l p = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro ij hi
      have h' := (Finset.mem_filter.mp hi).2
      exact h'.1.not_ge (by simpa using h h'.2.le)
    simp [e]

  | step t h _ ih => rw [List.length_cons, ih, inv_flip l _ t h]

lemma exists_sort (p : Equiv.Perm (Fin n)) :
    (∃ ts, Sorts l p ts) ∧ (∃ p : Equiv.Perm (Fin n), Monotone (l.level ∘ p.symm)) := by
  induction he : (inv l p).card using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases h : Monotone (l.level ∘ p.symm)
    · exact ⟨⟨_, .done h⟩, ⟨_, h⟩⟩
    have bad : ∃ t, l.level (p.symm (high t)) < l.level (p.symm (low t)) := by
      cases n with
      | zero => exact (h (fun {i} => Fin.elim0 i)).elim
      | succ n =>
        rw [Fin.monotone_iff_le_succ] at h
        obtain ⟨i, hi⟩ := not_forall.mp h
        exact ⟨⟨i.val, Nat.succ_le_succ i.isLt⟩, not_le.mp hi⟩
    obtain ⟨t,ht⟩ := bad
    have e := (inv_flip l p t ht).trans he
    obtain ⟨⟨_,hs⟩, hm⟩ := ih _ (Nat.lt_of_succ_le e.le) _ rfl
    exact ⟨⟨_, .step t ht hs⟩, hm⟩

/-- A reduced expression for crossing to the farthest partial flag:
sort the weakly decreasing initial level list into weakly increasing
order by adjacent swaps of strict inversions. -/
def Far (u : Fin m → ℕ) (ts : List (Turn n)) : Prop :=
  ∃ (l : Level u (Fin n)) (p : Equiv.Perm (Fin n)),
    Antitone (l.level ∘ p.symm) ∧ Sorts l p ts

lemma Far.length {ts : List (Turn n)} (h : Far u ts) :
    ts.length = FlagShape.dim u := by
  obtain ⟨l,p,h,s⟩ := h
  rw [turns_length l p ts s, ← l.card_pairs, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro ij _
  exact and_iff_left_of_imp (fun hij => by
    by_contra! bad
    exact hij.not_ge (by simpa using h bad))

lemma far_exists (hu : ∑ i, u i = n) : ∃ ts : List (Turn n), Far u ts := by
  let l : Level u (Fin n) := .ofCardEq u (by simp [hu])
  obtain ⟨p,h⟩ := (exists_sort l 1).2
  obtain ⟨ts,hs⟩ := (exists_sort l (p.trans Fin.revPerm)).1
  exact ⟨ts, l, p.trans Fin.revPerm, fun _ _ hi => h (Fin.rev_le_rev.mpr hi), hs⟩

end Bubble


lemma far_parade (a : Mosaic w) (k : Type) [CommRing k] :
    ∃ p : Parade a k, ∀ b : a.Block, Bubble.Far b.val.wt (p.legs b).turns := by
  choose ts h using fun b : a.Block => Bubble.far_exists (a.total _ b.property)
  exact ⟨⟨fun b => ⟨(ptIso k).hom ≫ ofPoint (Hall.room n), ts b⟩, fun b => (h b).length⟩, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
