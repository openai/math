module

public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook
public import Mathlib.Data.Finset.Card

/-!
# Fugue: multiplying along nonempty words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

variable {α : Type} [DecidableEq α]

/-- A partial multiplication graded by words. -/
structure Fugue (X : Finset α → Type*) where
  play {A B C} : CatWords A B C → X A → X B → X C
  braid {A B C} (h : CatWords A B C) (a b) : play h a b = play h.symm b a
  assoc {A B C D E H} (h : CatWords A B D) (i : CatWords D C H)
      (j : CatWords B C E) (k : CatWords A E H) (a b c) :
    play i (play h a b) c = play k a (play j b c)

private lemma tri {A B C D E H : Finset α}
    (h : CatWords A B D) (i : CatWords D C H) (k : CatWords A E H) :
    CatWords B C E := by
  apply deg_cat
  apply add_left_cancel (a := deg A)
  rw [← add_assoc, h.add, i.add, k.add]

namespace Fugue

variable {X : Finset α → Type*} (f : Fugue X) (x : ∀ i : α, X {i})

/-- Left-peeling parse. -/
inductive Read : {A : Finset α} → X A → Prop
| one (i) : Read (x i)
| step {i A B} (h : CatWords {i} A B) (a : X A) : Read a → Read (f.play h (x i) a)

variable {f x} {A B C : Finset α} {a : X A} {b : X B}

lemma Read.nonempty (h : f.Read x a) : A.Nonempty := by
  cases h with
  | one => exact Finset.singleton_nonempty _
  | step e => exact (Finset.singleton_nonempty _).mono e.left

private lemma impossible {i : α} (ha : A.Nonempty) (hb : B.Nonempty)
    (g : CatWords A B {i}) : False := by
  have ae : A = {i} := (Finset.subset_singleton_iff.mp g.left).resolve_left ha.ne_empty
  have be : B = {i} := (Finset.subset_singleton_iff.mp g.right).resolve_left hb.ne_empty
  simpa [ae, be] using g.disj

lemma Read.split {c : X C} (hc : f.Read x c)
    (ha : A.Nonempty) (hb : B.Nonempty) (g : CatWords A B C) :
    ∃ a b, f.Read x a ∧ f.Read x b ∧ c = f.play g a b := by
  induction hc generalizing A B with
  | one => exact (impossible ha hb g).elim
  | @step i D C h d hd ih =>
    have run {A B} (g : CatWords A B C) (hi : i ∈ A) (hb : B.Nonempty) :
        ∃ a b, f.Read x a ∧ f.Read x b ∧ f.play h (x i) d = f.play g a b := by
      have e : CatWords {i} (A.erase i) A := ⟨by simp, by simpa using Finset.insert_erase hi⟩
      have k := tri e g h
      rcases (A.erase i).eq_empty_or_nonempty with he|ne
      · rw [he] at k e
        have be : B = D := by simpa using k.eq
        have ae : {i} = A := by simpa using e.eq
        subst A
        subst B
        exact ⟨_, _, .one i, hd, rfl⟩
      obtain ⟨_, _, he, hb', rfl⟩ := ih ne hb k
      exact ⟨_, _, .step e _ he, hb', (f.assoc e g k h ..).symm⟩
    rcases Finset.mem_union.mp (g.eq.ge (h.left (Finset.mem_singleton_self i))) with hi|hi
    · exact run g hi hb
    obtain ⟨_, _, hb, ha, h⟩ := run g.symm hi ha
    exact ⟨_, _, ha, hb, h.trans (f.braid ..)⟩

lemma Read.single {i : α} {a : X {i}} (h : f.Read x a) : a = x i := by
  suffices ∀ C c, f.Read x (c : X C) → ∀ e : C = {i}, e ▸ c = (x i) by
    exact this _ _ h rfl
  rintro C c (_|⟨g,_,h⟩) e
  · have := Finset.singleton_inj.mp e
    subst i
    rfl
  · subst_vars
    exact (impossible (Finset.singleton_nonempty _) h.nonempty g).elim

lemma Read.unique (h : f.Read x a) {a'} (h' : f.Read x a') : a = a' := by
  induction h with
  | one => exact h'.single.symm
  | step g a ha ih =>
    obtain ⟨_, _, hi, ha', rfl⟩ := h'.split (Finset.singleton_nonempty _) ha.nonempty g
    rw [hi.single, ih ha']

variable (f x)

lemma exists_read (ha : A.Nonempty) : ∃ a : X A, f.Read x a := by
  induction A using Finset.induction_on with
  | empty => simp at ha
  | insert i A hi ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · rw [Finset.insert_empty]
      exact ⟨_, .one i⟩
    obtain ⟨_, h⟩ := ih ne
    exact ⟨_, .step (i:=i) ⟨by simpa, by simp⟩ _ h⟩

def merge (ha : A.Nonempty) := (f.exists_read x ha).choose

lemma read (ha : A.Nonempty) : f.Read x (f.merge x ha) :=
  (f.exists_read x ha).choose_spec

lemma first (i) : f.merge x (Finset.singleton_nonempty i) = x i :=
  (f.read x _).single

lemma split (g : CatWords A B C) (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) :
    f.merge x hc = f.play g (f.merge x ha) (f.merge x hb) := by
  obtain ⟨_, _, h, h', e⟩ := (f.read x hc).split ha hb g
  rw [e, h.unique (f.read x ha), h'.unique (f.read x hb)]

lemma localize (y : ∀ i : α, X {i}) (ha : A.Nonempty) (xy : ∀ i ∈ A, x i = y i) :
    f.merge x ha = f.merge y ha := by
  suffices ∀ A : Finset α, ∀ a : X A, f.Read x a → (∀ i ∈ A, x i = y i) → f.Read y a by
    exact (this _ _ (f.read x ha) xy).unique (f.read y ha)
  intro A a h
  induction h with
  | one i =>
    intro h
    rw [h i (by simp)]
    exact .one _
  | @step i _ _ g _ _ ih =>
    intro h
    rw [h i (g.left (by simp))]
    exact .step _ _ (ih (fun i hi => h i (g.right hi)))

end Fugue

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
