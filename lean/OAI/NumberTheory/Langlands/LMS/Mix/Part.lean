module

public import OAI.NumberTheory.Langlands.LMS.Mix.Support

/-!
# Grade components

A part is a summand of pure grade, universal for incoming maps of
that grade. It is unique up to canonical isomorphism. By support
peeling, each supported grade has a part.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}

structure Part (g : Rows.Grade C) (X : C) (A : Row C) where
  grade : A.grade = g
  inc : Mor A.obj X
  pr : Mor X A.obj
  splits : inc ≫ₐ pr = aid _
  univ {B : Row C} : B.grade = g → ∀ f : Mor B.obj X, f ≫ₐ pr ≫ₐ inc = f

namespace Part

attribute [simp] splits

def self (A : Row C) : Part A.grade A.obj A :=
  ⟨rfl, aid _, aid _, by simp, by simp⟩

variable (p : Part g X A) (q : Part g Y B) (r : Part g Z D)

include p q in
theorem same : A.Same B := p.grade.trans q.grade.symm

def tr (p : Part g X A) (e : IsoA X Y) : Part g Y A where
  grade := p.grade
  inc := p.inc ≫ₐ e.hom
  pr := e.inv ≫ₐ p.pr
  splits := by simp
  univ h f := by
    have := congrArg (· ≫ₐ e.hom) (p.univ h (f ≫ₐ e.inv))
    simpa using this

@[simp] theorem splits_seq (f : Mor A.obj Y) : p.inc ≫ₐ p.pr ≫ₐ f = f := by
  rw [← Mor.seq_assoc, p.splits, Mor.aid_seq]

def map (p : Part g X A) (q : Part g Y B) (f : Mor X Y) : Mor A.obj B.obj :=
  p.inc ≫ₐ f ≫ₐ q.pr

@[simp] theorem map_id : p.map p (aid X) = aid _ := by simp [map]

@[simp] theorem map_zero : p.map q 0 = 0 := by simp [map]

theorem map_add (f h : Mor X Y) : p.map q (f + h) = p.map q f + p.map q h := by
  simp [map, Mor.seq_add, Mor.add_seq]

theorem map_inc (f : Mor X Y) : p.map q f ≫ₐ q.inc = p.inc ≫ₐ f := by
  simpa [map] using q.univ p.grade (p.inc ≫ₐ f)

theorem map_seq (f : Mor X Y) (h : Mor Y Z) :
    p.map r (f ≫ₐ h) = p.map q f ≫ₐ q.map r h := by
  simpa [map] using congrArg (· ≫ₐ h ≫ₐ r.pr) (p.map_inc q f).symm

def iso (p : Part g X A) (q : Part g Y B) (e : IsoA X Y) : A.Iso B where
  hom := p.map q e.hom
  inv := q.map p e.inv
  hom_inv := by simp [← map_seq]
  inv_hom := by simp [← map_seq]
  same := p.same q

def change (p : Part g X A) (q : Part g X B) : A.Iso B := p.iso q (.refl X)

theorem map_tr (e : IsoA X Y) : p.map (p.tr e) e.hom = aid _ := by
  simp [map, tr]

def sum (p : Part g X A) (q : Part g Y B) : Part g (bip X Y) (p.same q).sum where
  grade := p.grade
  inc := bip.map p.inc q.inc
  pr := bip.map p.pr q.pr
  splits := by
    change bip.map .. ≫ₐ bip.map .. = aid (bip _ _)
    apply bip.ext_in <;> simp
  univ h f := by
    apply bip.ext_in
    · simpa using p.univ h (f ≫ₐ bip.fst)
    · simpa using q.univ h (f ≫ₐ bip.snd)

theorem sum_fst : (p.sum q).map p bip.fst = bip.fst := by simp [sum, map]

theorem sum_snd : (p.sum q).map q bip.snd = bip.snd := by simp [sum, map]

theorem sum_inl : p.map (p.sum q) bip.inl = bip.inl := by simp [sum, map]

theorem sum_inr : q.map (p.sum q) bip.inr = bip.inr := by simp [sum, map]

variable [Rows.Mixable C]

include p in
theorem mem : g ∈ supp X := by
  by_contra h
  apply A.not_isZero
  rw [IsZeroA, ← p.splits, vanish_in (A := A) (by rwa [p.grade]) p.inc, Mor.zero_seq]

def left (p : Part g X A) (hy : g ∉ supp Y) : Part g (bip X Y) A where
  grade := p.grade
  inc := p.inc ≫ₐ bip.inl
  pr := bip.fst ≫ₐ p.pr
  splits := by simp
  univ {B} h f := by
    apply bip.ext_in
    · simpa using p.univ h (f ≫ₐ bip.fst)
    · exact (vanish_in (A := B) (by rwa [h]) _).trans (vanish_in (A := B) (by rwa [h]) _).symm

def right (q : Part g Y B) (hx : g ∉ supp X) : Part g (bip X Y) B where
  grade := q.grade
  inc := q.inc ≫ₐ bip.inr
  pr := bip.snd ≫ₐ q.pr
  splits := by simp
  univ {D} h f := by
    apply bip.ext_in
    · exact (vanish_in (A := D) (by rwa [h]) _).trans (vanish_in (A := D) (by rwa [h]) _).symm
    · simpa using q.univ h (f ≫ₐ bip.snd)

theorem left_fst (hy : g ∉ supp Y) : (p.left hy).map p bip.fst = aid _ := by
  simp [left, map]

theorem left_inl (hy : g ∉ supp Y) : p.map (p.left hy) bip.inl = aid _ := by
  simp [left, map]

theorem right_snd (hx : g ∉ supp X) : (q.right hx).map q bip.snd = aid _ := by
  simp [right, map]

theorem right_inr (hx : g ∉ supp X) : q.map (q.right hx) bip.inr = aid _ := by
  simp [right, map]

end Part

variable [Rows.Mixable C]

theorem exists_part (h : g ∈ supp X) : ∃ A, Nonempty (Part g X A) := by
  obtain ⟨A, _, rfl, hy, ⟨e⟩⟩ := peel h
  exact ⟨_, ⟨((Part.self A).left hy).tr e⟩⟩

def compRow (h : g ∈ supp X) : Row C := (exists_part h).choose

def compPart (h : g ∈ supp X) : Part g X (compRow h) :=
  Classical.choice (exists_part h).choose_spec

/-- Case split on existence of a grade. -/
theorem cases_part (X : C) (g : Rows.Grade C) :
    (∃ A, Nonempty (Part g X A)) ∨ g ∉ supp X := by
  by_cases h : g ∈ supp X
  · exact .inl (exists_part h)
  · exact .inr h

end OAI.NumberTheory.Langlands.LMS.Mix
