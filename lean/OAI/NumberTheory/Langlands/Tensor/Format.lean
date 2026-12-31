module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Basic.Finite.Sigma

/-!
# Formats for placed tensors

The conventional multiple coordinates on a tensor (one index for each leg)
are often inconvenient: we might instead want to key the entries by tuples
of indices grouped in some way unrelated to the placement, or display only a
diagonal.

A `Format X α` says how to view `α` as a set of distinct coordinates in a
placed tensor with sites in `X`. It suffices to say for each `x : X` when
coordinates agree on all the legs at `x`. The format can be sparse, in which
case a tensor indexed by `α` is implicitly zero elsewhere.

We work in `Type`, and support infinite `α` at the format level.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- A distinct row of a placed array for each member of `α`. -/
structure Format (X α : Type) where
  /-- Equal on all legs at `x`. -/
  eqAt : X → α → α → Prop
  equiv : ∀ x, Equivalence (eqAt x)
  sep : ∀ {a b}, (∀ x, eqAt x a b) → a = b
  finite : {x | ∃ a b, ¬ eqAt x a b}.Finite

namespace Format

variable {X Y Z α β ι : Type}

@[ext]
theorem ext {A B : Format X α} (h : ∀ x a b, A.eqAt x a b ↔ B.eqAt x a b) : A = B := by
  have h' : A.eqAt = B.eqAt := by ext; apply h
  cases A; cases B
  cases h'
  rfl

@[simp, refl]
theorem eqAt_refl (A : Format X α) (x a) : A.eqAt x a a := (A.equiv x).refl _

@[symm]
theorem eqAt_symm {A : Format X α} {x a b} (h : A.eqAt x a b) : A.eqAt x b a :=
  (A.equiv x).symm h

theorem eqAt_trans {A : Format X α} {x a b c}
    (h : A.eqAt x a b) (k : A.eqAt x b c) : A.eqAt x a c :=
  (A.equiv x).trans h k

/-- Sites where not all coordinates agree. -/
def support (A : Format X α) : Finset X := A.finite.toFinset

theorem mem_support {A : Format X α} {x} :
    x ∈ A.support ↔ ∃ a b, ¬ A.eqAt x a b :=
  Set.Finite.mem_toFinset _

/-- Has support contained in `s`. -/
def On (A : Format X α) (s : Finset X) : Prop :=
  ∀ ⦃x⦄, x ∉ s → ∀ a b, A.eqAt x a b

theorem on_iff {A : Format X α} {s} : A.On s ↔ A.support ⊆ s := by
  constructor
  · intro h x hx
    obtain ⟨a, b, hn⟩ := mem_support.mp hx
    exact Classical.byContradiction fun k => hn (h k a b)
  · intro h x hx a b
    by_contra hn
    exact hx (h (mem_support.mpr ⟨a, b, hn⟩))

theorem on_support (A : Format X α) : A.On A.support :=
  on_iff.mpr (fun _ h => h)

theorem On.mono {A : Format X α} {s t : Finset X} (h : A.On s) (k : s ⊆ t) : A.On t :=
  fun _ hx => h fun hxs => hx (k hxs)

/-- Every mixture of two coordinates at one site is also a coordinate.
For nonempty `α`, means the format indexes a full rectangular array. -/
def IsFull (A : Format X α) : Prop :=
  ∀ x a b, ∃ c, A.eqAt x c a ∧ ∀ y, y ≠ x → A.eqAt y c b

/-- Format with no active site. -/
def triv [Subsingleton α] : Format X α where
  eqAt _ _ _ := True
  equiv _ := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  sep _ := Subsingleton.elim _ _
  finite := by simp

@[simp] theorem triv_eqAt [Subsingleton α] (x : X) (a b : α) : triv.eqAt x a b :=
  trivial

instance [Subsingleton α] : Subsingleton (Format X α) :=
  ⟨fun _ _ => ext (fun x a b => by cases Subsingleton.elim a b; simp)⟩

/-- Same index readable at each site of `s`. -/
def diag (s : Finset X) (hs : s.Nonempty) : Format X α where
  eqAt x a b := x ∈ s → a = b
  equiv x := ⟨fun _ _ => rfl, fun h hx => (h hx).symm,
    fun h k hx => (h hx).trans (k hx)⟩
  sep h := hs.elim (fun x hx => h x hx)
  finite := by
    apply s.finite_toSet.subset
    rintro x ⟨a, b, h⟩
    exact Classical.byContradiction fun k => h (fun hx => False.elim (k hx))

@[simp] theorem diag_eqAt (s : Finset X) hs (x : X) (a b : α) :
    (diag s hs).eqAt x a b ↔ (x ∈ s → a = b) := Iff.rfl

/-- Single leg at `x`. -/
def single (x : X) : Format X α := diag {x} (Finset.singleton_nonempty _)

@[simp] theorem single_eqAt (x y : X) (a b : α) :
    (single x).eqAt y a b ↔ (y = x → a = b) := by simp [single]

/-- Select coordinates. -/
def pull (A : Format X β) (f : α ↪ β) : Format X α where
  eqAt x a b := A.eqAt x (f a) (f b)
  equiv x := ⟨fun _ => A.eqAt_refl x _, fun h => eqAt_symm h,
    fun h k => eqAt_trans h k⟩
  sep h := f.injective (A.sep h)
  finite := A.finite.subset (by rintro x ⟨a, b, h⟩; exact ⟨_, _, h⟩)

@[simp] theorem pull_eqAt (A : Format X β) (f : α ↪ β) (x a b) :
    (A.pull f).eqAt x a b ↔ A.eqAt x (f a) (f b) := Iff.rfl

/-- Move sites. -/
def map (A : Format X α) (f : X → Y) : Format Y α where
  eqAt y a b := ∀ x, f x = y → A.eqAt x a b
  equiv _ := ⟨fun _ _ _ => A.eqAt_refl _ _, fun h x hx => eqAt_symm (h x hx),
    fun h k x hx => eqAt_trans (h x hx) (k x hx)⟩
  sep h := A.sep (fun x => h _ x rfl)
  finite := by
    apply (A.finite.image f).subset
    rintro y ⟨a, b, h⟩
    obtain ⟨x, hx⟩ := not_forall.mp h
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hx
    exact ⟨x, ⟨_, _, hn⟩, e⟩

@[simp] theorem map_eqAt (A : Format X α) (f : X → Y) (y a b) :
    (A.map f).eqAt y a b ↔ ∀ x, f x = y → A.eqAt x a b := Iff.rfl

/-- Juxtapose. -/
def prod (A : Format X α) (B : Format X β) : Format X (α × β) where
  eqAt x a b := A.eqAt x a.1 b.1 ∧ B.eqAt x a.2 b.2
  equiv _ :=
    ⟨fun _ => ⟨A.eqAt_refl _ _, B.eqAt_refl _ _⟩,
     fun h => ⟨eqAt_symm h.1, eqAt_symm h.2⟩,
     fun h k => ⟨eqAt_trans h.1 k.1, eqAt_trans h.2 k.2⟩⟩
  sep h := Prod.ext (A.sep fun x => (h x).1) (B.sep fun x => (h x).2)
  finite := by
    apply (A.finite.union B.finite).subset
    rintro x ⟨a, b, h⟩
    by_cases h₁ : A.eqAt x a.1 b.1
    · right; exact ⟨a.2, b.2, fun h₂ => h ⟨h₁, h₂⟩⟩
    · left; exact ⟨_, _, h₁⟩

@[simp] theorem prod_eqAt (A : Format X α) (B : Format X β) (x a b) :
    (A.prod B).eqAt x a b ↔ A.eqAt x a.1 b.1 ∧ B.eqAt x a.2 b.2 := Iff.rfl

/-- Juxtapose a family. -/
def pi {α : ι → Type} [Finite ι] (A : ∀ i, Format X (α i)) : Format X (∀ i, α i) where
  eqAt x a b := ∀ i, (A i).eqAt x (a i) (b i)
  equiv _ := ⟨fun _ i => (A i).eqAt_refl _ _, fun h i => eqAt_symm (h i),
    fun h k i => eqAt_trans (h i) (k i)⟩
  sep h := funext (fun i => (A i).sep (fun x => h x i))
  finite := by
    apply (Set.finite_iUnion (fun i => (A i).finite)).subset
    rintro x ⟨a, b, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, _, _, hi⟩

@[simp] theorem pi_eqAt {α : ι → Type} [Finite ι]
    (A : ∀ i, Format X (α i)) (x a b) :
    (pi A).eqAt x a b ↔ ∀ i, (A i).eqAt x (a i) (b i) := Iff.rfl

section Direct

variable {α : ι → Type}

/-- Direct sum, with summand tag available at each site of `s`. -/
def direct (s : Finset X) (hs : s.Nonempty) (A : ∀ i, Format X (α i))
    (hA : ∀ i, (A i).On s) : Format X (Σ i, α i) where
  eqAt x u v := x ∈ s → ∃ i a b, u = ⟨i, a⟩ ∧ v = ⟨i, b⟩ ∧ (A i).eqAt x a b
  equiv x := by
    refine ⟨fun u _ => ⟨u.1, u.2, u.2, rfl, rfl, eqAt_refl _ _ _⟩, ?_, ?_⟩
    · intro u v h hx
      obtain ⟨i, a, b, e, d, r⟩ := h hx
      exact ⟨i, b, a, d, e, eqAt_symm r⟩
    · intro u v w h k hx
      obtain ⟨i, a, b, rfl, rfl, r⟩ := h hx
      obtain ⟨j, c, d, e, rfl, t⟩ := k hx
      cases e
      exact ⟨i, a, d, rfl, rfl, eqAt_trans r t⟩
  sep := by
    intro u v h
    obtain ⟨x₀, hx₀⟩ := hs
    obtain ⟨i, a, b, rfl, rfl, _⟩ := h x₀ hx₀
    apply congrArg (Sigma.mk i)
    apply (A i).sep
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨j, c, d, e, f, r⟩ := h x hx
      cases e
      cases f
      exact r
    · exact hA i hx a b
  finite := by
    apply s.finite_toSet.subset
    rintro x ⟨a, b, h⟩
    exact (Classical.not_imp.mp h).1

variable (s : Finset X) (hs : s.Nonempty) (A : ∀ i, Format X (α i))
    (hA : ∀ i, (A i).On s)

theorem on_direct : (direct s hs A hA).On s :=
  fun _ hx _ _ h => (hx h).elim

@[simp] theorem direct_eqAt_same (x i a b) :
    (direct s hs A hA).eqAt x ⟨i, a⟩ ⟨i, b⟩ ↔ (A i).eqAt x a b := by
  refine ⟨fun h => ?_, fun h _ => ⟨i, a, b, rfl, rfl, h⟩⟩
  by_cases hx : x ∈ s
  · obtain ⟨j, c, d, e, f, r⟩ := h hx
    cases e
    cases f
    exact r
  · exact hA i hx a b

theorem direct_eqAt_tag (x u v) (hx : x ∈ s)
    (h : (direct s hs A hA).eqAt x u v) : u.1 = v.1 := by
  obtain ⟨_, _, _, rfl, rfl, _⟩ := h hx
  rfl

end Direct
end Format
end OAI.NumberTheory.Langlands.Tensor
