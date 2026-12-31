module

public import OAI.Probability.Langlands.Amal.Degree
public import OAI.Probability.Langlands.Amal.Alg
public import Mathlib.Algebra.Group.Subgroup.Basic
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite words and graded arrows

A word object (bar) consists of an A-object together with a grading
by multidegrees on the palette. We allow finitely many pieces, realized
by orthogonal idempotents, including many per degree.

Arrows are the mass-preserving slot operators: additive span of single
labels/coefficients limited to one cell of equal degree and only using
the prefix slots of that degree.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.Probability.Langlands.Amal

open scoped Ac

/-- Code for a finite set. -/
inductive Parts
 | one
 | plus (l r : Parts)
 | times (l r : Parts)

@[instance_reducible] def Parts.ty : Parts → Type :=
  Parts.rec Unit (fun _ _ => Sum) (fun _ _ => Prod)

instance : ∀ p : Parts, Fintype p.ty :=
  Parts.rec (inferInstanceAs (Fintype Unit))
    (fun p q _ _ => inferInstanceAs (Fintype (p.ty ⊕ q.ty)))
    (fun p q _ _ => inferInstanceAs (Fintype (p.ty × q.ty)))

structure Bar (κ : Type) (A : Ac.{0}) where
  b : A
  parts : Parts
  d : parts.ty → Degree κ
  pr : parts.ty → Mor b b
  diag (i) : pr i ≫ₐ pr i = pr i
  off {i j} : i ≠ j → pr i ≫ₐ pr j = 0
  total : ∑ i, pr i = aid _

namespace Bar

open Alg

variable {Λ κ : Type} {A : Ac.{0}}

local notation "S" => Slots Λ κ

abbrev ix (X : Bar κ A) := X.parts.ty

variable {X Y Z : Bar κ A}

attribute [simp] diag

structure Cell (X Y : Bar κ A) (i : X.ix) (j : Y.ix) (a : Mor X.b Y.b) : Prop where
  deg : X.d i = Y.d j
  left : X.pr i ≫ₐ a = a
  right : a ≫ₐ Y.pr j = a

variable {i : X.ix} {j j' : Y.ix} {k : Z.ix} {a : Mor X.b Y.b} {b : Mor Y.b Z.b}

theorem Cell.seq (ha : Cell X Y i j a) (hb : Cell Y Z j k b) :
    Cell X Z i k (a ≫ₐ b) :=
  ⟨ha.deg.trans hb.deg, by rw [← Mor.seq_assoc, ha.left], by rw [Mor.seq_assoc, hb.right]⟩

theorem Cell.ne (ha : Cell X Y i j a) (hb : Cell Y Z j' k b) (h : j ≠ j') :
    a ≫ₐ b = 0 := by
  rw [← ha.right, ← hb.left, Mor.seq_assoc, ← Mor.seq_assoc (Y.pr j), Y.off h]
  simp

theorem pr_cell (X : Bar κ A) (i) : Cell X X i i (X.pr i) :=
  ⟨rfl, X.diag i, X.diag i⟩

inductive Graded (X Y : Bar κ A) : Arr S X.b Y.b → Prop
 | zero : Graded X Y 0
 | add {f g} : Graded X Y f → Graded X Y g → Graded X Y (f+g)
 | atom {i : X.ix} {j : Y.ix} {a : Mor X.b Y.b} {e : S} : Cell X Y i j a → e.Fits (X.d i) → Graded X Y (Alg.atom e a)

variable {f : Arr (Slots Λ κ) X.b Y.b}

theorem atom_neg {U V : A} (e : S) (a : Mor U V) : atom e (-a) = -atom e a :=
  map_neg (AddMonoidHom.mk' _ (atom_add e)) a

theorem Graded.neg (h : Graded X Y f) : Graded X Y (-f) := by
  induction h with
  | zero => simpa using (Graded.zero (Λ := Λ) (X := X) (Y := Y))
  | add _ _ ha hb => rw [neg_add]; exact ha.add hb
  | atom ha he =>
    rw [← atom_neg]
    exact .atom ⟨ha.deg, by simp [ha.left], by simp [ha.right]⟩ he

def gradedSub (Λ : Type) (X Y : Bar κ A) :
    AddSubgroup (Arr (Slots Λ κ) X.b Y.b) where
  carrier := {f | Graded X Y f}
  zero_mem' := Graded.zero
  add_mem' := Graded.add
  neg_mem' := Graded.neg

theorem graded_sum {ι : Type} [Fintype ι] {f : ι → Arr S X.b Y.b}
    (hf : ∀ i, Graded X Y (f i)) : Graded X Y (∑ i, f i) :=
  (gradedSub Λ X Y).sum_mem fun i _ => hf i

theorem Graded.seq (hf : Graded X Y f) {g : Arr S Y.b Z.b} (hg : Graded Y Z g) :
    Graded X Z (f ≫ₐ g) := by
  induction hf with
  | zero => rw [Mor.zero_seq]; exact .zero
  | add _ _ ha hb => rw [Mor.add_seq]; exact ha.add hb
  | @atom i j _ _ ha he =>
    induction hg with
    | zero => rw [Mor.seq_zero]; exact .zero
    | add _ _ ha hb => rw [Mor.seq_add]; exact ha.add hb

    | @atom j' k _ _ hb hd =>
      rw [atom_seq]
      by_cases h : j = j'
      · subst j'
        exact .atom (ha.seq hb) (he.mul (by rw [ha.deg]; exact hd))
      · rw [ha.ne hb h, Alg.atom_zero]
        exact .zero

theorem atom_sum {ι : Type} [Fintype ι] {U V : A} (e : S) (a : ι → Mor U V) :
    atom e (∑ i, a i) = ∑ i, atom e (a i) :=
  map_sum (AddMonoidHom.mk' _ (atom_add e)) a _

theorem mark_total (X : Bar κ A) :
    ∑ i, atom (1 : S) (X.pr i) = aid _ := by
  rw [← atom_sum, X.total]
  rfl

theorem graded_left (h : ∀ i, Graded X Y (atom 1 (X.pr i) ≫ₐ f)) :
    Graded X Y f := by
  have hh := graded_sum h
  rwa [← Mor.sum_seq, mark_total, Mor.aid_seq] at hh

theorem ext_left (X : Bar κ A) {V : A} {f g : Arr S X.b V}
    (h : ∀ i, atom 1 (X.pr i) ≫ₐ f = atom 1 (X.pr i) ≫ₐ g) : f = g := by
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => h i
  simpa only [← Mor.sum_seq, mark_total, Mor.aid_seq] using hh

structure Thread (X Y : Bar κ A) (i : X.ix) (j : Y.ix) (a : Mor X.b Y.b) : Prop where
  deg : X.d i = Y.d j
  commute : X.pr i ≫ₐ a = a ≫ₐ Y.pr j

theorem Thread.cell (h : Thread X Y i j a) : Cell X Y i j (X.pr i ≫ₐ a) :=
  ⟨h.deg, by rw [← Mor.seq_assoc, diag], by rw [h.commute, Mor.seq_assoc, diag]⟩

theorem thread_id (X : Bar κ A) (i) : Thread X X i i (aid X.b) := ⟨rfl, by simp⟩

theorem Thread.seq (ha : Thread X Y i j a) (hb : Thread Y Z j k b) :
    Thread X Z i k (a ≫ₐ b) :=
  ⟨ha.deg.trans hb.deg, by rw [← Mor.seq_assoc, ha.commute, Mor.seq_assoc, hb.commute]; simp⟩

theorem Thread.inv {e : IsoA X.b Y.b} (h : Thread X Y i j e.hom) : Thread Y X j i e.inv := by
  refine ⟨h.deg.symm, ?_⟩
  calc
    _ = e.inv ≫ₐ (e.hom ≫ₐ Y.pr j) ≫ₐ e.inv := by simp
    _ = _ := by rw [← h.commute]; simp

def Straight (X Y : Bar κ A) (a : Mor X.b Y.b) : Prop :=
  ∀ i, ∃ j, Thread X Y i j a

theorem Straight.graded (h : Straight X Y a) :
    Graded X Y (atom (1 : S) a) := by
  apply graded_left
  intro i
  obtain ⟨j,hj⟩ := h i
  rw [atom_seq, one_mul]
  exact .atom hj.cell Slots.one_fits

theorem straight_id (X : Bar κ A) : Straight X X (aid X.b) :=
  fun i => ⟨i, thread_id X i⟩

theorem graded_right (h : ∀ j, ∃ i, Thread X Y i j a) :
    Graded X Y (atom (1 : S) a) := by
  have hh : ∀ j, Graded X Y (atom (1 : S) a ≫ₐ atom 1 (Y.pr j)) := by
    intro j
    obtain ⟨i,hi⟩ := h j
    rw [atom_seq, one_mul, ← hi.commute]
    exact .atom hi.cell Slots.one_fits
  have := graded_sum hh
  rwa [← Mor.seq_sum, mark_total, Mor.seq_aid] at this

end Bar

end OAI.Probability.Langlands.Amal

/-!
# Word category
-/


namespace OAI.Probability.Langlands.Amal

open Alg
open scoped Ac

variable {Λ κ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ κ

namespace Bar

abbrev whole (d : Degree κ) (U : A) : Bar κ A where
  b := U
  parts := .one
  d _ := d
  pr _ := aid U
  diag _ := by simp
  off := by rintro ⟨⟩ ⟨⟩ h; exact (h rfl).elim
  total := by change (∑ _ : Unit, aid U) = _; rw [Fintype.sum_unique]

theorem whole_cell (d : Degree κ) {U V : A} (a : Mor U V) :
    Cell (whole d U) (whole d V) () () a :=
  ⟨rfl, Mor.aid_seq a, Mor.seq_aid a⟩

@[instance_reducible] def plus (X Y : Bar κ A) : Bar κ A where
  b := bip X.b Y.b
  parts := .plus X.parts Y.parts
  d := Sum.elim X.d Y.d
  pr := Sum.elim
    (fun i => bip.fst ≫ₐ X.pr i ≫ₐ bip.inl)
    (fun j => bip.snd ≫ₐ Y.pr j ≫ₐ bip.inr)
  diag := by
    rintro (i|j)
    · simp; rw [← Mor.seq_assoc (X.pr i), diag]
    · simp; rw [← Mor.seq_assoc (Y.pr j), diag]

  off := by
    rintro (i|i) (j|j) h
    · simp
      rw [← Mor.seq_assoc (X.pr i), X.off (fun he => h (congrArg _ he))]
      simp
    · simp
    · simp
    · simp
      rw [← Mor.seq_assoc (Y.pr i), Y.off (fun he => h (congrArg _ he))]
      simp
  total := by
    change (∑ i : X.ix ⊕ Y.ix, Sum.elim (fun i => bip.fst ≫ₐ X.pr i ≫ₐ bip.inl)
      (fun j => bip.snd ≫ₐ Y.pr j ≫ₐ bip.inr) i) = aid (bip X.b Y.b)
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Mor.seq_sum, ← Mor.sum_seq, total,
      Mor.aid_seq, bip.total]

variable (X Y : Bar κ A)

theorem inl_straight : Straight X (plus X Y) bip.inl :=
  fun i => ⟨Sum.inl i, rfl, by simp [plus]⟩

theorem inr_straight : Straight Y (plus X Y) bip.inr :=
  fun j => ⟨Sum.inr j, rfl, by simp [plus]⟩

theorem fst_graded : Graded (plus X Y) X (atom (1 : S) bip.fst) :=
  graded_right fun i => ⟨Sum.inl i, rfl, by simp [plus]⟩

theorem snd_graded : Graded (plus X Y) Y (atom (1 : S) bip.snd) :=
  graded_right fun j => ⟨Sum.inr j, rfl, by simp [plus]⟩

end Bar

open Bar in
def Words (Λ κ : Type) (A : Ac.{0}) : Ac.{0} where
  Carrier := Bar κ A
  Hom X Y := gradedSub Λ X Y
  id X := ⟨aid _, (straight_id X).graded⟩
  seq f g := ⟨f.val ≫ₐ g.val, Graded.seq f.property g.property⟩
  id_seq f := Subtype.ext (Mor.aid_seq f.val)
  seq_id f := Subtype.ext (Mor.seq_aid f.val)
  seq_assoc f g h := Subtype.ext (Mor.seq_assoc f.val g.val h.val)
  add_seq f f' g := Subtype.ext (Mor.add_seq f.val f'.val g.val)
  seq_add f g g' := Subtype.ext (Mor.seq_add f.val g.val g'.val)
  zero := whole 0 0
  id_zero := Subtype.ext (show aid (obj (Slots Λ κ) (0 : A)) = 0 by
    simp [aid_eq, Mor.aid_zero])
  plus := plus
  fst := ⟨atom 1 bip.fst, fst_graded _ _⟩
  snd := ⟨atom 1 bip.snd, snd_graded _ _⟩
  inl := ⟨atom 1 bip.inl, (inl_straight _ _).graded⟩
  inr := ⟨atom 1 bip.inr, (inr_straight _ _).graded⟩
  inl_fst _ _ := by apply Subtype.ext; simp [aid_eq]
  inl_snd _ _ := by apply Subtype.ext; simp
  inr_fst _ _ := by apply Subtype.ext; simp
  inr_snd _ _ := by apply Subtype.ext; simp [aid_eq]
  total _ _ := by apply Subtype.ext; simp [aid_eq, ← atom_add, plus]

namespace Words

@[instance_reducible] def bar (X : Words Λ κ A) : Bar κ A := X

@[instance_reducible] def lift (Λ : Type) (X : Bar κ A) : Words Λ κ A := X

@[instance_reducible] def flat : AF (Words Λ κ A) (Alg S A) where
  obj X := obj S (bar X).b
  map f := Subtype.val f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

variable {X Y : Words Λ κ A}

/-- Flattened slot arrow. -/
def strip (f : Mor X Y) : Arr S (bar X).b (bar Y).b := flat.map f

theorem graded (f : Mor X Y) : Bar.Graded (bar X) (bar Y) (strip f) :=
  Subtype.property f

theorem ext {f g : Mor X Y} (h : strip f = strip g) : f = g :=
  Subtype.ext h

def wrap (X Y : Words Λ κ A) (f : Arr S (bar X).b (bar Y).b)
    (h : Bar.Graded (bar X) (bar Y) f) : Mor X Y :=
  ⟨f, h⟩

@[simp] theorem strip_wrap (X Y : Words Λ κ A) (f) (h) :
    strip (wrap X Y f h) = f := rfl

@[simp] theorem strip_seq {Z : Words Λ κ A} (f : Mor X Y) (g : Mor Y Z) :
    strip (f ≫ₐ g) = strip f ≫ₐ strip g := rfl

@[simp] theorem strip_aid : strip (aid X) = aid _ := rfl

@[simp] theorem strip_add (f g : Mor X Y) : strip (f+g) = strip f + strip g := rfl

/-- Lift a piecewise-compatible structural isomorphism. -/
def threadIso (X Y : Words Λ κ A) (e : IsoA (bar X).b (bar Y).b)
    (hl : Bar.Straight (bar X) (bar Y) e.hom) :
    IsoA X Y where
  hom := wrap X Y _ hl.graded
  inv := wrap Y X (atom 1 e.inv) (Bar.graded_right (by
    intro i; obtain ⟨j,h⟩ := hl i; exact ⟨j,h.inv⟩))
  hom_inv := by apply ext; simp [aid_eq]
  inv_hom := by apply ext; simp [aid_eq]

end Words

end OAI.Probability.Langlands.Amal
