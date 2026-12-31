module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Chamber
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Grid of tropical bids

For variant of Paper 4, Sections 40, 51, Contact, with a sum of slightly
shifted tropical metrics. Local readings. We show
that an active tuple (chamber) can be detected by a single competing branch,
namely the product of just the active sections of the **tied** chunks
(with a suitable weight). If this branch is within a margin of the winning
cost, the chamber is unambiguous, including even the cheapest color in any
chunk of the chamber that has a unique active color, and the competing
branch remains in its reliable range (its individual sections are close
to cheapest). This gives the desired localized change in the reserve bid.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

/-- Costs at a single site. Costs may be capped above (incl. to treat
an infinite reading); we use them only when not far from cheapest
in their chunk. -/
structure Grid (J I : Type*) where
  cost : J → I → ℝ

namespace Grid

variable {J I : Type*} [Fintype I] [Nonempty I] (G : Grid J I)

def bid (j : J) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (G.cost j)

def close (τ : ℝ) (j : J) : Finset I :=
  Finset.univ.filter (fun i ↦ G.cost j i ≤ G.bid j + τ)

lemma bid_le (j : J) (i : I) : G.bid j ≤ G.cost j i :=
  Finset.inf'_le _ (Finset.mem_univ _)

lemma best (j : J) : ∃ i, G.cost j i = G.bid j := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (G.cost j)
  exact ⟨i, h.symm⟩

variable {G} {τ υ : ℝ} {j : J} {i : I}

lemma mem_close :
    i ∈ G.close τ j ↔ G.cost j i ≤ G.bid j + τ := by
  simp [close]

lemma close_mono (G : Grid J I) (h : τ ≤ υ) (j : J) :
    G.close τ j ⊆ G.close υ j :=
  fun _ hi ↦ mem_close.mpr ((mem_close.mp hi).trans (by gcongr))

lemma active :
    i ∈ G.close 0 j ↔ G.cost j i = G.bid j := by
  rw [mem_close, add_zero]
  exact ⟨fun h ↦ le_antisymm h (G.bid_le ..), Eq.le⟩

lemma close_nonempty (G : Grid J I) (h : 0 ≤ τ) (j : J) :
    (G.close τ j).Nonempty := by
  obtain ⟨i, hi⟩ := G.best j
  exact ⟨i, G.close_mono h j (active.mpr hi)⟩

lemma active_of_unique (h : 0 ≤ τ) (hi : i ∈ G.close τ j)
    (u : (G.close τ j).card ≤ 1) : G.cost j i = G.bid j := by
  obtain ⟨k, hk⟩ := G.best j
  rwa [Finset.card_le_one.mp u i hi k (G.close_mono h j (active.mpr hk))]

variable [Fintype J]

/-- Excess cost of the competing branch. In each tied chunk the
excess is averaged, so that the degree (power of the line used)
is unchanged. -/
def penalty (G : Grid J I) (A : J → Finset I) : ℝ :=
  ∑ j ∈ tied A, (∑ i ∈ A j, (G.cost j i - G.bid j)) / (A j).card

omit [Fintype J] in
private lemma term_nonneg (G : Grid J I) (j : J) (s : Finset I) :
    0 ≤ (∑ i ∈ s, (G.cost j i - G.bid j)) / s.card :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (G.bid_le ..))
    (Nat.cast_nonneg _)

lemma penalty_nonneg (G : Grid J I) (A : J → Finset I) :
    0 ≤ G.penalty A :=
  Finset.sum_nonneg fun _ _ ↦ G.term_nonneg ..

lemma penalty_zero (G : Grid J I) :
    G.penalty (G.close 0) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.sum_eq_zero (fun i hi ↦ sub_eq_zero.mpr (active.mp hi)), zero_div]

variable {A : J → Finset I}

lemma penalty_close (hj : j ∈ tied A) (hi : i ∈ A j) :
    G.cost j i - G.bid j ≤ G.penalty A * (A j).card := by
  have hp : 0 < ((A j).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  calc
    _ ≤ ∑ k ∈ A j, (G.cost j k - G.bid j) :=
      Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (G.bid_le ..)) hi
    _ ≤ _ := (div_le_iff₀ hp).mp (Finset.single_le_sum
      (fun l _ ↦ G.term_nonneg l (A l)) hj)

variable [LinearOrder J] [LinearOrder I] {d : ℕ}

/-- Regularity even testing colors that are *almost* active.
Ray dimension `d`, precision `τ`. -/
structure Regular (G : Grid J I) (d : ℕ) (τ : ℝ) : Prop where
  nonneg : 0 ≤ τ
  sorted : Sorted (G.close τ)
  card_le : (colors (G.close τ)).card ≤ d + 1

lemma Regular.weaken (h : G.Regular d τ) (h₀ : 0 ≤ υ) (h₁ : υ ≤ τ) :
    G.Regular d υ where
  nonneg := h₀
  sorted := ⟨G.close_nonempty h₀,
    fun hj _ _ hx hy ↦ h.sorted.pairwise_le hj (G.close_mono h₁ _ hx) (G.close_mono h₁ _ hy)⟩
  card_le := (Finset.card_le_card (colors_mono (G.close_mono h₁))).trans h.card_le

lemma Regular.zero (h : G.Regular d τ) : G.Regular d 0 :=
  h.weaken le_rfl h.nonneg

/-- Chamber detection by the competing branch. -/
lemma Regular.detect (h : G.Regular d τ) (hd : 0 < d)
    (ha : Chamber d A) (hp : G.penalty A * (d+1) ≤ τ) :
    A = G.close τ := by
  refine ha.unique hd h.sorted h.card_le fun j hj i hi ↦ ?_
  have hc : (A j).card ≤ d+1 :=
    (Finset.card_le_card (fun i hi ↦ (mem_colors i).mpr ⟨j, hi⟩)).trans ha.card_le
  have hc' : ((A j).card : ℝ) ≤ d+1 := by exact_mod_cast hc
  rw [mem_close, add_comm, ← sub_le_iff_le_add]
  exact (penalty_close hj hi).trans
    ((mul_le_mul_of_nonneg_left hc' (G.penalty_nonneg _)).trans hp)

/-- A charging tuple can have no other near-active color. -/
lemma Regular.eq_close (h : G.Regular d τ) (hd : 0 < d)
    (ha : Chamber d (G.close 0)) :
    G.close 0 = G.close τ :=
  h.detect hd ha (by rw [penalty_zero, zero_mul]; exact h.nonneg)

end Grid

/-! ## Lexicographic shift -/

namespace Shift

/-- Small perturbation favoring smaller colors in earlier chunks;
a natural number so that we can directly construct rational shifts. -/
def weight {J I : Type*} [LinearOrder J] [LinearOrder I] [Fintype J] [Fintype I]
    (j : J) (i : I) : ℕ :=
  (Finset.univ.filter (j < ·)).card * (Finset.univ.filter (· < i)).card

variable {J I : Type*} [LinearOrder J] [LinearOrder I] [Fintype J] [Fintype I]

lemma bound (j : J) (i : I) :
    weight j i ≤ Fintype.card J * Fintype.card I :=
  Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)

/-- Strictly Monge by at least 1. -/
lemma strict {a b : J} (hab : a < b) {i j : I} (hij : i < j) :
    weight a i + weight b j < weight b i + weight a j := by
  have X : (Finset.univ.filter (b < ·)).card < (Finset.univ.filter (a < ·)).card := by
    apply Finset.card_lt_card
    refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hab.trans (Finset.mem_filter.mp hx).2⟩, fun h ↦ ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩))).2
  have Y : (Finset.univ.filter (· < i)).card < (Finset.univ.filter (· < j)).card := by
    apply Finset.card_lt_card
    refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans (Finset.mem_filter.mp hx).2 hij⟩, fun h ↦ ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))).2
  rw [add_comm]
  exact mul_add_mul_lt_mul_add_mul X Y

/-- Shift a common list by `δ` units per weight in each chunk. -/
def grid (J : Type*) [LinearOrder J] [Fintype J] (δ : ℝ) (f : I → ℝ) :
    Grid J I where
  cost j i := f i + δ * weight j i

variable {δ τ : ℝ}

lemma bounds (hδ : 0 ≤ δ) (f : I → ℝ) (j : J) (i : I) :
    f i ≤ (grid J δ f).cost j i ∧
    (grid J δ f).cost j i ≤ f i + δ * (Fintype.card J * Fintype.card I) :=
  ⟨le_add_of_nonneg_right (mul_nonneg hδ (Nat.cast_nonneg _)),
   add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast bound j i) hδ)⟩

variable [Nonempty I]

lemma close_bound (hδ : 0 ≤ δ) {f : I → ℝ} {j : J} {i : I}
    (hi : i ∈ (grid J δ f).close τ j) (k : I) :
    f i ≤ f k + δ * (Fintype.card J * Fintype.card I) + τ :=
  (bounds hδ f j i).1.trans ((Grid.mem_close.mp hi).trans
    (add_le_add ((Grid.bid_le _ j k).trans (bounds hδ f j k).2) le_rfl))

lemma sorted (hτ : 0 ≤ τ) (hδ : 2*τ < δ) (f : I → ℝ) :
    Sorted ((grid J δ f).close τ) := by
  refine ⟨Grid.close_nonempty _ hτ, ?_⟩
  intro a b hab j i hj hi
  by_contra! hij
  have c : (weight a i : ℝ) + weight b j + 1 ≤ weight b i + weight a j := by
    exact_mod_cast Nat.succ_le_of_lt (strict hab hij)
  have x := (Grid.mem_close.mp hj).trans (add_le_add (Grid.bid_le _ a i) le_rfl)
  have y := (Grid.mem_close.mp hi).trans (add_le_add (Grid.bid_le _ b j) le_rfl)
  simp only [grid] at x y
  have h : 0 ≤ δ := by linarith only [hτ, hδ]
  linarith only [x, y, mul_le_mul_of_nonneg_left c h, hδ]

end Shift

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
