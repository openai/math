module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSL
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bit bookkeeping: Boolean calculus

This file provides composition rules for `Bit` and `Test`, quantifiers over
a finite type (or finset), and the indexing rules (`pull`, `comp`, `extend`).
Case splits combine potentially partial witnesses (`by_cases`, `cover`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

/-! ### Parallel derivations -/

theorem Makes.iUnion [Finite I] {D : I → Signals σ} (h : ∀ i, Makes w S k (D i)) :
    Makes w S (Nat.card I * k) (⋃ i, D i) := by
  let := Fintype.ofFinite I
  have aux (a : Finset I) : Makes w S (a.card * k) (⋃ i ∈ a, D i) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact Makes.stop (Set.empty_subset _)
    | @insert i a hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using aux Finset.univ

theorem Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I * k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h

theorem Codec.Easy.make {c : Codec α} {x : σ → α} (h : c.Easy w S k x) :
    Makes w S (c.len * k) (c.ofFn x) :=
  Makes.range h

theorem Makes.gateFin {D : Signals σ} (h : Makes w S k D) {n : ℕ} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))

namespace Bit

theorem gate [Finite I] {a : I → σ → Bool}
    (h : ∀ i, Bit w S k (a i)) (hw : Nat.card I ≤ max 4 w) (f : (I → Bool) → Bool) :
    Bit w S (Nat.card I * k + 1) (fun s => f (a · s)) := by
  let e := Finite.equivFin I
  simpa using (Makes.range h).gateFin hw (fun i => a (e.symm i))
    (fun i => ⟨_, rfl⟩) (fun u => f fun i => u (e i))

variable {a b c : σ → Bool}

theorem map (h : Bit w S k a) (f : Bool → Bool) :
    Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))

theorem map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a, b]
    (by simp [Fin.forall_fin_two]) (fun x => f (x 0) (x 1))

theorem map₃ (h : Bit w S k a) (g : Bit w S l b) (i : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) :
    Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union i).gateFin (n:=3) (by omega) ![a, b, c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))

theorem not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _

theorem and (h : Bit w S k a) (g : Bit w S l b) :
    Bit w S (k+l+1) (fun s => a s && b s) := h.map₂ g _

theorem or (h : Bit w S k a) (g : Bit w S l b) :
    Bit w S (k+l+1) (fun s => a s || b s) := h.map₂ g _

theorem eq (h : Bit w S k a) (g : Bit w S l b) :
    Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)

end Bit

namespace Test
variable {P Q : σ → Prop}

theorem map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun s => f (P s)) :=
  (h.bit.map (fun b => decide (f (b = true)))).test.congr (by simp)

theorem map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun s => f (P s) (Q s)) :=
  (h.bit.map₂ g.bit (fun b c => decide (f (b = true) (c = true)))).test.congr (by simp)

theorem not (h : Test w S k P) : Test w S (k+1) (fun s => ¬ P s) := h.map _

theorem and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∧ Q s) := h.map₂ g (· ∧ ·)

theorem or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∨ Q s) := h.map₂ g (· ∨ ·)

theorem imp (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s → Q s) := h.map₂ g (· → ·)

theorem iff (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ↔ Q s) := h.map₂ g (· ↔ ·)

theorem ball (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∀ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const True : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).and (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega

theorem bex (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∃ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const False : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).or (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega

theorem all [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∀ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)

theorem ex [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∃ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using bex Finset.univ (fun i _ => h i)

end Test

/-! ### Change of indexing set -/

/-- Regulations for situations in `σ` reindexed along `f : τ → σ`. -/
def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ :=
  (fun b => b ∘ f) '' S

theorem Signals.pull_insert (a : σ → Bool) (f : τ → σ) :
    Signals.pull (insert a S) f = insert (a ∘ f) (S.pull f) := Set.image_insert_eq

theorem Signals.available_pull (S : Signals σ) (f : τ → σ) :
    available (S.pull f) = (available S).pull f := by
  unfold pull available
  rw [Set.image_union, ← Set.range_comp]
  rfl

theorem Signals.pull_range (a : I → σ → Bool) (f : τ → σ) :
    Signals.pull (Set.range a) f = Set.range (fun i => a i ∘ f) := by
  unfold pull
  rw [← Set.range_comp]
  rfl

theorem Codec.pull_src (c : Codec σ) (f : τ → σ) :
    c.src.pull f = c.ofFn f := Signals.pull_range ..

theorem Makes.pull {D : Signals σ} (h : Makes w S k D) (f : τ → σ) :
    Makes w (S.pull f) k (D.pull f) := by
  induction h with
  | stop hd =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono hd
  | step hn a ha gate _ ih =>
    rw [Signals.pull_insert] at ih
    refine step hn (fun i => a i ∘ f) ?_ gate ih
    rw [Signals.available_pull]
    exact fun i => ⟨_, ha i, rfl⟩

theorem Bit.pull {b : σ → Bool} (h : Bit w S k b) (f : τ → σ) :
    Bit w (S.pull f) k (fun t => b (f t)) :=
  (Makes.pull h f).bit ⟨b, rfl, rfl⟩

theorem Test.pull {P : σ → Prop} (h : Test w S k P) (f : τ → σ) :
    Test w (S.pull f) k (fun t => P (f t)) := Bit.pull h f

theorem Digits.pull {z : σ → ℤ} (h : Digits w S k z) (f : τ → σ) :
    Digits w (S.pull f) k (fun t => z (f t)) :=
  fun i => (h i).pull f

theorem Codec.Easy.pull {c : Codec α} {x : σ → α} (h : c.Easy w S k x) (f : τ → σ) :
    c.Easy w (S.pull f) k (fun t => x (f t)) :=
  fun i => (h i).pull f

section Comp
variable {c : Codec τ} {y : σ → τ}

/-- Composition. -/
theorem Bit.comp {b : τ → Bool} (h : Bit w c.src k b) (g : c.Easy w S l y) :
    Bit w S (c.len*l + k) (fun s => b (y s)) := by
  have a := h.pull y
  rw [c.pull_src] at a
  exact a.after g.make

theorem Test.comp {P : τ → Prop} (h : Test w c.src k P) (g : c.Easy w S l y) :
    Test w S (c.len*l + k) (fun s => P (y s)) := Bit.comp h g

theorem Digits.comp {z : τ → ℤ} (h : Digits w c.src k z) (g : c.Easy w S l y) :
    Digits w S (c.len*l + k) (fun s => z (y s)) :=
  fun i => (h i).comp g

theorem Codec.Easy.comp {d : Codec α} {x : τ → α} (h : d.Easy w c.src k x)
    (g : c.Easy w S l y) :
    d.Easy w S (c.len*l + k) (fun s => x (y s)) :=
  fun i => (h i).comp g

end Comp

section CompWord
variable [Finite I] {u : σ → I → Bool}

theorem Bit.comp_word {b : (I → Bool) → Bool} (h : Bit w (coords I) k b) (g : ∀ i, Bit w S l (u · i)) :
    Bit w S (Nat.card I*l + k) (fun s => b (u s)) :=
  Bit.comp (c := Codec.word I) h g

theorem Test.comp_word {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S l (u · i)) :
    Test w S (Nat.card I*l + k) (fun s => P (u s)) :=
  Test.comp (c := Codec.word I) h g

theorem Test.rewire {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => P (u s)) := by
  simpa using h.comp_word g

end CompWord

/-- Derivations on an image can be performed without a promise; some
totalization of their promised outputs is obtained. -/
theorem Makes.extend {D : Signals σ} (h : Makes w S k D) {f : σ → τ}
    {T : Signals τ} (hs : S ⊆ T.pull f) :
    ∃ E : Signals τ, Makes w T k E ∧ D ⊆ E.pull f := by
  induction h generalizing T with
  | stop hd =>
    refine ⟨_, stop (Set.Subset.refl _), hd.trans ?_⟩
    rw [← Signals.available_pull]
    exact available_sup (hs.trans Set.subset_union_left)
  | step hn a ha gate _ ih =>
    have hex (i) : a i ∈ (available T).pull f := by
      rw [← Signals.available_pull]
      exact available_sup (hs.trans Set.subset_union_left) (ha i)
    choose b hb he using hex
    rw [← funext he] at ih
    obtain ⟨E, hE, hsub⟩ :=
      ih (T := insert (fun y => gate (b · y)) T)
        (by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs)
    exact ⟨E, step hn b hb gate hE, hsub⟩

theorem Bit.extend {f : τ → σ} {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_, hE, hsub⟩ := Makes.extend h (Set.Subset.refl _)
  obtain ⟨a, ha, he⟩ := hsub (Set.mem_singleton b)
  exact ⟨a, hE.bit ha, congrFun he⟩

theorem Test.extend {f : τ → σ} {P : τ → Prop} (h : Test w (S.pull f) k P) :
    ∃ Q, Test w S k Q ∧ ∀ t, Q (f t) ↔ P t := by
  obtain ⟨_, ha, he⟩ := h.bit.extend
  exact ⟨_, ha.test, by simp [he]⟩

theorem coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src :=
  Signals.pull_range ..

theorem Bit.extend_src {c : Codec α} {b : α → Bool} (h : Bit w c.src k b) :
    ∃ a, Bit w (coords c.idx) k a ∧ ∀ x, a (c.val x) = b x :=
  Bit.extend (by rwa [coords_pull_val])

theorem Test.extend_src {c : Codec α} {P : α → Prop} (h : Test w c.src k P) :
    ∃ Q, Test w (coords c.idx) k Q ∧ ∀ x, Q (c.val x) ↔ P x :=
  Test.extend (by rwa [coords_pull_val])

/-! ### Decisions -/

theorem Bit.ite {P : σ → Prop} [DecidablePred P] {a b : σ → Bool}
    (h : Test w S k P) (g : Bit w S l a) (i : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g i (fun d u v => if d then u else v)).congr (by simp)

theorem Test.ite {P : σ → Prop} [DecidablePred P] {A B : σ → Prop}
    (h : Test w S k P) (g : Test w S l A) (i : Test w S m B) :
    Test w S (k+l+m+1) (fun s => if P s then A s else B s) :=
  (Bit.ite h g.bit i.bit).test.congr (by intro s; by_cases t : P s <;> simp [t])

theorem Digits.ite {P : σ → Prop} [DecidablePred P] {x y : σ → ℤ}
    (h : Test w S k P) (g : Digits w S l x) (i : Digits w S m y) :
    Digits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])

theorem Codec.Easy.ite {c : Codec α} {P : σ → Prop} [DecidablePred P] {x y : σ → α}
    (h : Test w S k P) (g : c.Easy w S l x) (i : c.Easy w S m y) :
    c.Easy w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])

/-- Case analysis. `.pull` is used to formalize the promise of each branch. -/
theorem Bit.by_cases {P : σ → Prop} {a : σ → Bool}
    (h : Test w S k P)
    (yes : Bit w (S.pull Subtype.val) l (fun s : {s // P s} => a s.val))
    (no : Bit w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => a s.val)) :
    Bit w S (k+l+m+1) a := by
  obtain ⟨_, hy, hy'⟩ := yes.extend
  obtain ⟨_, hn, hn'⟩ := no.extend
  apply (ite h hy hn).congr
  intro s
  split
  · exact hy' ⟨_, by assumption⟩
  · exact hn' ⟨_, by assumption⟩

theorem Test.by_cases {P Q : σ → Prop}
    (h : Test w S k P)
    (yes : Test w (S.pull Subtype.val) l (fun s : {s // P s} => Q s.val))
    (no : Test w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => Q s.val)) :
    Test w S (k+l+m+1) Q :=
  Bit.by_cases h yes no

theorem Digits.by_cases {P : σ → Prop} {x : σ → ℤ}
    (h : Test w S k P)
    (yes : Digits w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : Digits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    Digits w S (k+l+m+1) x :=
  fun j => Bit.by_cases h (yes j) (no j)

theorem Codec.Easy.by_cases {c : Codec α} {P : σ → Prop} {x : σ → α}
    (h : Test w S k P)
    (yes : c.Easy w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : c.Easy w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    c.Easy w S (k+l+m+1) x :=
  fun j => Bit.by_cases h (yes j) (no j)

section Cover

variable [Finite I] {P : I → σ → Prop}

/-- Case analysis, many-way. -/
theorem Bit.cover {a : σ → Bool}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Bit w (S.pull Subtype.val) l (fun s : {s // P i s} => a s.val)) :
    Bit w S (Nat.card I * (k+l+2)) a := by
  choose b hb he using fun i => (g i).extend
  apply test_bit_iff.mp
  apply (Test.ex (fun i => (h i).and (hb i).test)).congr
  intro s
  constructor
  · rintro ⟨i, hi, hi'⟩
    exact (he i ⟨s,hi⟩).symm.trans hi'
  · intro hs
    obtain ⟨i, hi⟩ := hall s
    exact ⟨i, hi, (he i ⟨s,hi⟩).trans hs⟩

theorem Test.cover {Q : σ → Prop}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Test w (S.pull Subtype.val) l (fun s : {s // P i s} => Q s.val)) :
    Test w S (Nat.card I * (k+l+2)) Q :=
  Bit.cover h hall g

theorem Digits.cover {x : σ → ℤ}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Digits w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    Digits w S (Nat.card I * (k+l+2)) x :=
  fun j => Bit.cover h hall (fun i => g i j)

theorem Codec.Easy.cover {c : Codec α} {x : σ → α}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, c.Easy w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    c.Easy w S (Nat.card I * (k+l+2)) x :=
  fun j => Bit.cover h hall (fun i => g i j)

end Cover

/-! ### Structured labels -/

namespace Codec

variable {c : Codec α} {d : Codec β} {x y : σ → α}

theorem Easy.eq (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S (c.len * (k+l+2)) (fun s => x s = y s) :=
  (Test.all (fun i => (h i).eq (g i))).congr
    (fun _ => ⟨fun ha => c.inj (funext ha), by simp +contextual⟩)

theorem Easy.eq_const (h : c.Easy w S k x) (a : α) :
    Test w S (c.len * (k+2)) (fun s => x s = a) :=
  h.eq (l:=0) (.const a)

/-- Any function can be applied to a value encoded in few bits. -/
theorem Easy.gate (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → Bool) :
    Bit w S (c.len*k+1) (fun s => f (x s)) := by
  let g := Function.extend c.val f (fun _ => false)
  exact (Bit.gate h hw g).congr (fun s => c.inj.extend_apply ..)

theorem Easy.gate_test (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (P : α → Prop) :
    Test w S (c.len*k+1) (fun s => P (x s)) :=
  h.gate hw (fun a => decide (P a))

theorem Easy.gate_digits (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℤ) :
    Digits w S (c.len*k+1) (fun s => f (x s)) :=
  fun j => h.gate hw (fun a => (f a).testBit j)

theorem Easy.gate_easy (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → β) :
    d.Easy w S (c.len*k+1) (fun s => f (x s)) :=
  fun j => h.gate hw (fun a => d.val (f a) j)

theorem fast_short (hw : c.len ≤ max 4 w) : c.Fast w (c.len+1) where
  len_le := by omega
  test := by
    have h := Bit.gate (I:=c.idx) (fun i => Bit.coord (k:=0) i) hw
      (fun u => decide (u ∈ Set.range c.val))
    exact (h.test.congr (by simp)).mono (by simp)

/-- Partial-domain test `R` over a fast codec can be enforced on arbitrary strings. -/
theorem Fast.test_exists (h : c.Fast w k) {R : α → Prop} (g : Test w c.src l R) :
    Test w (coords c.idx) (k+l+1) (fun u => ∃ a, c.val a = u ∧ R a) := by
  obtain ⟨Q,hQ,he⟩ := g.extend_src
  refine (h.test.and hQ).congr ?_
  rintro u
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,rfl,(he a).mp ha⟩
  · rintro ⟨a,rfl,ha⟩
    exact ⟨⟨a,rfl⟩,(he a).mpr ha⟩

theorem Fast.check (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S l (u · i)) :
    Test w S (c.len*l + k) (fun s => u s ∈ Set.range c.val) :=
  h.test.comp_word hu

theorem Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => u s ∈ Set.range c.val) := by
  simpa using h.check u hu

@[simp] theorem len_word [Finite I] : (word I).len = Nat.card I := rfl

theorem fast_word (I : Type) [Finite I] : (word I).Fast w (Nat.card I) where
  len_le := le_rfl
  test := (Test.const True).congr (fun u => (iff_true_intro ⟨u,rfl⟩).symm)

@[simp] theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp

theorem easy_bool_iff {a : σ → Bool} : bool.Easy w S k a ↔ Bit w S k a :=
  ⟨fun h => h (), fun h _ => h⟩

theorem fast_bool : bool.Fast w 1 where
  len_le := len_bool.le
  test := (Test.const True).congr
    (fun u => (iff_true_intro ⟨u (),funext (by rintro ⟨⟩; rfl)⟩).symm)

@[simp] theorem len_trivial [Subsingleton α] : (Codec.trivial α).len = 0 := by
  change Nat.card Empty = 0
  simp

theorem easy_trivial [Subsingleton α] : (Codec.trivial α).Easy w S k x := fun i => Empty.elim i

theorem fast_trivial (α : Type) [Subsingleton α] : (Codec.trivial α).Fast w 0 where
  len_le := len_trivial.le
  test := (Test.const (Nonempty α)).congr
    (fun _ => ⟨fun ⟨a⟩ => ⟨a,funext fun i => Empty.elim i⟩, fun ⟨a,_⟩ => ⟨a⟩⟩)

/-! ### Repacking -/

@[simp] theorem len_restrict (f : β → α) (hf) : (c.restrict f hf).len = c.len := rfl
@[simp] theorem len_equiv (e : β ≃ α) : (c.equiv e).len = c.len := rfl
@[simp] theorem len_subtype (p : α → Prop) : (c.subtype p).len = c.len := rfl

theorem easy_restrict_iff {f : β → α} {hf} {z : σ → β} :
    (c.restrict f hf).Easy w S k z ↔ c.Easy w S k (fun s => f (z s)) := Iff.rfl

theorem easy_equiv_iff {e : β ≃ α} {z : σ → β} :
    (c.equiv e).Easy w S k z ↔ c.Easy w S k (fun s => e (z s)) := Iff.rfl

theorem easy_subtype_iff {p : α → Prop} {z : σ → {a // p a}} :
    (c.subtype p).Easy w S k z ↔ c.Easy w S k (fun s => (z s).val) := Iff.rfl

theorem Easy.val {p : α → Prop} {z : σ → {a // p a}} (h : (c.subtype p).Easy w S k z) :
    c.Easy w S k (fun s => (z s).val) := h

theorem Fast.restrict (h : c.Fast w k) {f : β → α} {hf : Function.Injective f}
    (g : Test w c.src l (fun x => x ∈ Set.range f)) :
    (c.restrict f hf).Fast w (k+l+1) where
  len_le := h.len_le.trans (by omega)
  test := (h.test_exists g).congr (fun _ =>
    ⟨by rintro ⟨_,ha,⟨b,rfl⟩⟩; exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨_,hb,⟨b,rfl⟩⟩⟩)

theorem Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k where
  len_le := h.len_le
  test := h.test.congr (fun _ =>
    ⟨fun ⟨a,ha⟩ => by
      obtain ⟨b,rfl⟩ := e.surjective a
      exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨e b,hb⟩⟩)

theorem Fast.subtype (h : c.Fast w k) {p : α → Prop} (g : Test w c.src l p) :
    (c.subtype p).Fast w (k+l+1) :=
  h.restrict (g.congr (fun a => ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,
    by rintro ⟨b,rfl⟩; exact b.property⟩))

/-! ### Product -/

@[simp] theorem len_prod : (c.prod d).len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl

theorem easy_prod_iff {z : σ → α × β} :
    (c.prod d).Easy w S k z ↔
      c.Easy w S k (fun s => (z s).1) ∧ d.Easy w S k (fun s => (z s).2) :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨h,g⟩ (i|j)
      · exact h i
      · exact g j⟩

theorem Easy.fst {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    c.Easy w S k (fun s => (z s).1) := (easy_prod_iff.mp h).1

theorem Easy.snd {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    d.Easy w S k (fun s => (z s).2) := (easy_prod_iff.mp h).2

theorem Easy.prod {z : σ → β} (h : c.Easy w S k x) (g : d.Easy w S k z) :
    (c.prod d).Easy w S k (fun s => (x s, z s)) :=
  easy_prod_iff.mpr ⟨h,g⟩

theorem Fast.prod (h : c.Fast w k) (g : d.Fast w l) :
    (c.prod d).Fast w (k+l+1) where
  len_le := by rw [len_prod]; exact (Nat.add_le_add h.len_le g.len_le).trans (by omega)
  test := by
    apply ((h.check_input (fun u i => u (.inl i)) (fun _ => .coord _)).and
      (g.check_input (fun u j => u (.inr j)) (fun _ => .coord _))).congr
    intro u
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨(a,b), funext ?_⟩
      rintro (i|j)
      · exact congrFun ha i
      · exact congrFun hb j
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩

/-! ### Array -/

section Pi
variable {A : I → Type} {e : ∀ i, Codec (A i)}

@[simp] theorem len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := by
  change Nat.card (Σ i, (e i).idx) = _
  rw [Nat.card_sigma]
  rfl

variable [Finite I]

theorem easy_pi_iff {z : σ → ∀ i, A i} :
    (pi e).Easy w S k z ↔ ∀ i, (e i).Easy w S k (fun s => z s i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h i j⟩

theorem Easy.apply {z : σ → ∀ i, A i} (h : (Codec.pi e).Easy w S k z) (i : I) :
    (e i).Easy w S k (fun s => z s i) := easy_pi_iff.mp h i

theorem Easy.pi {z : ∀ i, σ → A i} (h : ∀ i, (e i).Easy w S k (z i)) :
    (Codec.pi e).Easy w S k (fun s i => z i s) := easy_pi_iff.mpr h

theorem Fast.pi (h : ∀ i, (e i).Fast w k) :
    (Codec.pi e).Fast w (Nat.card I * (k+1)) where
  len_le := by
    let := Fintype.ofFinite I
    rw [len_pi]
    calc
      _ ≤ ∑ _ : I, (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (by omega)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  test := by
    apply (Test.all (fun i => (h i).check_input (fun u j => u ⟨i,j⟩)
      (fun _ => .coord _))).congr
    intro u
    constructor
    · intro ha
      choose a he using ha
      exact ⟨a, funext (fun ⟨i,j⟩ => congrFun (he i) j)⟩
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩

end Pi

/-! ### Option -/

@[simp] theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Nat.card_sum, len]

theorem Easy.some (h : c.Easy w S k x) : c.option.Easy w S k (fun s => some (x s)) := by
  rintro (_|i)
  · exact Bit.const true
  · exact h i

theorem Easy.isSome {z : σ → Option α} (h : c.option.Easy w S k z) :
    Bit w S k (fun s => (z s).isSome) := h (.inl ())

theorem Easy.of_some (h : c.option.Easy w S k (fun s => Option.some (x s))) :
    c.Easy w S k x := fun i => h (.inr i)

theorem Easy.get {z : σ → Option α} (h : c.option.Easy w S k z)
    (g : ∀ s, (z s).isSome) :
    c.Easy w S k (fun s => (z s).get (g s)) :=
  of_some (h.congr (by simp))

theorem Fast.option (h : c.Fast w k) : c.option.Fast w (3*k+1) where
  len_le := by
    rw [len_option]
    have := h.len_le
    omega
  test := by
    let v (u : c.option.idx → Bool) (i : c.idx) := u (.inr i)
    have hv : ∀ i, Bit w (coords c.option.idx) 0 (v · i) := fun _ => Bit.coord _
    have yes := h.check_input v hv
    have no := Test.all (fun i => (hv i).eq (.const (k:=0) false))
    have b := Bit.coord (I:=c.option.idx) (w:=w) (k:=0) (.inl ())
    refine ((b.test.ite yes no).congr ?_).mono ?_
    · intro u
      constructor
      · intro hu
        split at hu
        · obtain ⟨a,ha⟩ := hu
          refine ⟨some a, funext ?_⟩
          rintro (_|i)
          · exact (by symm; assumption : true = u (.inl ()))
          · exact congrFun ha i
        · rename_i h0
          refine ⟨none, funext ?_⟩
          rintro (_|i)
          · exact (Bool.eq_false_iff.mpr h0).symm
          · exact (hu i).symm
      · rintro ⟨(_|a),rfl⟩
        · rw [ite_eq_right (by intro h0; cases h0)]
          exact fun _ => rfl
        · rw [ite_eq_left (by rfl)]
          exact ⟨a,rfl⟩
    · have : Nat.card c.idx ≤ k := h.len_le
      omega

/-! ### Tagged sum -/

@[simp] theorem len_sum : (c.sum d).len = (1 + c.len) + (1 + d.len) := by simp [sum]

theorem Easy.inl (h : c.Easy w S k x) :
    (c.sum d).Easy w S k (fun s => Sum.inl (x s)) :=
  h.some.prod (.const none : d.option.Easy ..)

theorem Easy.inr {z : σ → β} (h : d.Easy w S k z) :
    (c.sum d).Easy w S k (fun s => Sum.inr (z s)) :=
  (.const none : c.option.Easy w S k _).prod h.some

namespace Easy
variable {z : σ → α ⊕ β}

theorem getLeft? (h : (c.sum d).Easy w S k z) :
    c.option.Easy w S k (fun s => (z s).getLeft?) :=
  ((easy_restrict_iff.mp h).fst).congr (by intro s; cases z s <;> rfl)

theorem getRight? (h : (c.sum d).Easy w S k z) :
    d.option.Easy w S k (fun s => (z s).getRight?) :=
  ((easy_restrict_iff.mp h).snd).congr (by intro s; cases z s <;> rfl)

theorem isLeft (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun s => (z s).isLeft) :=
  h.getLeft?.isSome.congr (by intro s; cases z s <;> rfl)

theorem isRight (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun s => (z s).isRight) :=
  h.getRight?.isSome.congr (by intro s; cases z s <;> rfl)

theorem getLeft (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isLeft) :
    c.Easy w S k (fun s => (z s).getLeft (g s)) :=
  of_some (h.getLeft?.congr (by simp))

theorem getRight (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isRight) :
    d.Easy w S k (fun s => (z s).getRight (g s)) :=
  of_some (h.getRight?.congr (by simp))

end Easy

theorem Fast.sum (h : c.Fast w k) (g : d.Fast w l) :
    (c.sum d).Fast w (3*(k+l)+5) := by
  refine ((h.option.prod g.option).restrict (l:=1) ?_).mono (by omega)
  have hd := Easy.id (w:=w) (k:=0) (c.option.prod d.option)
  refine ((hd.fst.isSome.map₂ hd.snd.isSome (· != ·)).test).congr ?_
  rintro ⟨(_|a),(_|b)⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
  · exact iff_of_true rfl ⟨.inr b,rfl⟩
  · exact iff_of_true rfl ⟨.inl a,rfl⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)

end Codec

/-! ### Array indexing on derived values -/

section Lookup

variable [Finite I] {c : Codec I} {i : σ → I}

/-- Parallel table lookup when the table itself can vary. -/
theorem Bit.lookup {a : I → σ → Bool}
    (hi : c.Easy w S k i) (h : ∀ j, Bit w S l (a j)) :
    Bit w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  cover hi.eq_const (fun s => ⟨_, rfl⟩)
    (fun j => ((h j).pull Subtype.val).congr (fun s => by rw [s.property]))

theorem Test.lookup {p : I → σ → Prop}
    (hi : c.Easy w S k i) (h : ∀ j, Test w S l (p j)) :
    Test w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => p (i s) s) :=
  Bit.lookup hi h

theorem Digits.lookup {a : I → σ → ℤ}
    (hi : c.Easy w S k i) (h : ∀ j, Digits w S l (a j)) :
    Digits w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  fun n => Bit.lookup hi (fun j => h j n)

theorem Codec.Easy.lookup {d : Codec α} {a : I → σ → α}
    (hi : c.Easy w S k i) (h : ∀ j, d.Easy w S l (a j)) :
    d.Easy w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  fun n => Bit.lookup hi (fun j => h j n)

end Lookup

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
