module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Crossings of lines

We select crossings on a group with square-order multiplication kernel,
avoiding triple points. No analytic geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

/-- Quadratic fiber size of multiplication. -/
def RootCounts (T : Type) [AddCommGroup T] : Prop :=
  ∀ a : ℤ, a ≠ 0 → ∀ b : T, ∃ e : Fin (a.natAbs^2) ↪ T,
    ∀ z, a • z = b ↔ z ∈ Set.range e

variable {J T : Type} [AddCommGroup T]

/-- Formal crossing index. -/
abbrev Vertex (r : J → ℤ) (p : ℤ) :=
  (j : J) × Fin ((p - r j).natAbs^2)

theorem vertex_card [Fintype J] (r : J → ℤ) (p : ℤ) :
    (Fintype.card (Vertex r p) : ℤ) = ∑ j, (p - r j)^2 := by
  simp [Vertex]

/-- Coordinate on a graph. -/
def line (p : ℤ) (s z : T) : T := s + p • z

@[simp] theorem line_zero (s z : T) : line 0 s z = s := by
  simp [line]

theorem line_eq (p q : ℤ) (s t z : T) :
    line p s z = line q t z ↔ (p - q) • z = t - s := by
  rw [sub_zsmul, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, add_comm _ s]
  rfl

theorem RootCounts.crossings (hr : RootCounts T) (p q : ℤ) (s t : T) :
    ∃ e : Fin ((p - q).natAbs^2) ↪ T, (∀ i, line p s (e i) = line q t (e i)) ∧
      (p ≠ q → ∀ z, line p s z = line q t z → z ∈ Set.range e) := by
  by_cases h : p = q
  · have : IsEmpty (Fin ((p - q).natAbs^2)) := by rw [h]; simp
    exact ⟨⟨isEmptyElim, fun {i} => isEmptyElim i⟩, isEmptyElim, fun hn => (hn h).elim⟩
  · obtain ⟨e, he⟩ := hr _ (sub_ne_zero.mpr h) (t - s)
    simp only [line_eq]
    exact ⟨e, fun i => (he _).mpr ⟨i,rfl⟩, fun _ z => (he z).mp⟩

variable (r : J → ℤ) (b : J → T)

/-- A line meets no two nonparallel-to-it lines simultaneously. -/
def Untangled (p : ℤ) (s : T) : Prop :=
  ∀ j k, p ≠ r j → p ≠ r k → ∀ z,
    line p s z = line (r j) (b j) z →
    line p s z = line (r k) (b k) z → j = k

theorem vertex_ne (p : ℤ) (v : Vertex r p) : p ≠ r v.1 := by
  intro h
  have : (p-r v.1).natAbs^2 = 0 := by rw [← h]; simp
  exact (Nat.not_lt_zero v.2) (v.2.isLt.trans_le this.le)

theorem vertices (hr : RootCounts T) (p : ℤ) (s : T)
    (hu : Untangled r b p s) :
    ∃ e : Vertex r p ↪ T, ∀ v, line p s (e v) = line (r v.1) (b v.1) (e v) := by
  choose f hf hh using (fun j => hr.crossings p (r j) s (b j))
  refine ⟨⟨fun v => f v.1 v.2, ?_⟩, fun v => hf v.1 v.2⟩
  rintro ⟨j,i⟩ ⟨k,l⟩ (he : f j i = f k l)
  have := hu j k (vertex_ne r p ⟨j,i⟩) (vertex_ne r p ⟨k,l⟩) _ (hf j i) (he ▸ hf k l)
  subst k
  cases (f j).injective he
  rfl

/-- A sequence of fresh vertical fibers can avoid both pair crossings
and all graph values at specified test points. -/
theorem verticals [Fintype J] [Infinite T] (hr : RootCounts T)
    (hb : Function.Injective b) (W : Finset T) :
    ∃ a : ℕ ↪ T, (∀ n, Untangled r b 0 (a n)) ∧
      ∀ n z, z ∈ W → ∀ j, a n ≠ line (r j) (b j) z := by
  choose f hf he using (fun i j => hr.crossings (r i) (r j) (b i) (b j))
  let cross : ((i : J) × Vertex r (r i)) → T :=
    fun u => line (r u.1) (b u.1) (f u.1 u.2.1 u.2.2)
  let test : W × J → T := fun u => line (r u.2) (b u.2) u.1
  let a := ((Set.finite_range cross).union (Set.finite_range test)).infinite_compl.natEmbedding _
  refine ⟨⟨fun n => a n, Subtype.val_injective.comp a.injective⟩, ?_, ?_⟩
  · intro n j k _ _ z hj hk
    rw [line_zero] at hj hk
    have eq := hj.symm.trans hk
    by_cases h : r j = r k
    · rw [h] at eq
      exact hb (add_right_cancel eq)
    · obtain ⟨u,rfl⟩ := he j k h z eq
      exact False.elim ((a n).property (Or.inl ⟨⟨j,k,u⟩,hj.symm⟩))
  · intro n z hz j h
    exact (a n).property (Or.inr ⟨(⟨z,hz⟩,j),h.symm⟩)

/-- Obstacle indexed by `i,j,k`. -/
def Triple (i j k : J) : Prop :=
  r i ≠ r j ∧ r i ≠ r k ∧ j ≠ k ∧
    ∃ z, line (r i) (b i) z = line (r j) (b j) z ∧
         line (r i) (b i) z = line (r k) (b k) z

theorem untangled_of_no_triple (h : ∀ i j k, ¬ Triple r b i j k) (i : J) :
    Untangled r b (r i) (b i) := by
  intro j k hj hk z hzj hzk
  exact not_ne_iff.mp fun hne => h i j k ⟨hj,hk,hne,z,hzj,hzk⟩

/-- Given the other coordinates, only a bounded number of intercepts
in coordinate `k` can create this obstacle. -/
theorem triple_sparse (hr : RootCounts T) (i j k : J) (S : Finset T)
    (h : ∀ t ∈ S, ∃ b' : J → T, (∀ u, u ≠ k → b' u = b u) ∧
      b' k = t ∧ Triple r b' i j k) :
    S.card ≤ (r i - r j).natAbs^2 := by
  classical
  obtain ⟨e, _, he⟩ := hr.crossings (r i) (r j) (b i) (b j)
  let f := fun t => line (r i) (b i) (e t) - r k • (e t)
  have sub : S ⊆ Finset.univ.image f := by
    intro t ht
    obtain ⟨b', hb, rfl, hij, hik, hjk, z, hj, hk⟩ := h t ht
    have hi : i ≠ k := fun he => hik (congrArg r he)
    rw [hb i hi] at hj hk
    rw [hb j hjk] at hj
    obtain ⟨u,rfl⟩ := he hij z hj
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, sub_eq_iff_eq_add.mpr hk⟩
  simpa using (Finset.card_le_card sub).trans Finset.card_image_le

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
