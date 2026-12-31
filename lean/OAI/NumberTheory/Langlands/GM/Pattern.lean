module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Matrix support patterns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix
variable {J : Type}
local notation "B" => Matrix J J ℂ

def Pattern (R : J → J → Prop) (X : B) : Prop :=
  ∀ i j, X i j ≠ 0 → R i j

def patternSpace (R : J → J → Prop) : Submodule ℂ B where
  carrier := {X | Pattern R X}
  zero_mem' _ _ h := (h rfl).elim
  add_mem' {X Y} hx hy i j h := by
    by_cases e : X i j = 0
    · exact hy i j (by simpa [e] using h)
    exact hx i j e
  smul_mem' c _ hx i j h := hx i j (fun e => h <| by simp [e])

namespace Pattern

variable {R S T : J → J → Prop} {X Y : Matrix J J ℂ}

lemma mono (hx : Pattern R X) (h : ∀ i j, R i j → S i j) : Pattern S X :=
  fun i j e => h i j (hx i j e)

lemma add (hx : Pattern R X) (hy : Pattern R Y) : Pattern R (X + Y) :=
  (patternSpace R).add_mem hx hy

lemma smul (hx : Pattern R X) (c : ℂ) : Pattern R (c • X) :=
  (patternSpace R).smul_mem _ hx

lemma sub (hx : Pattern R X) (hy : Pattern R Y) : Pattern R (X - Y) :=
  (patternSpace R).sub_mem hx hy

lemma neg (hx : Pattern R X) : Pattern R (-X) := (patternSpace R).neg_mem hx


lemma one [DecidableEq J] (h : ∀ i, R i i) : Pattern R 1 := by
  intro i j he
  obtain rfl := show i = j by simpa [one_apply] using he
  exact h i

lemma adj (hx : Pattern R X) (h : ∀ i j, R j i → S i j) : Pattern S Xᴴ :=
  fun i j he => h i j (hx j i (by simpa using he))

variable [Fintype J]

lemma mul (hx : Pattern R X) (hy : Pattern S Y)
    (h : ∀ i j k, R i j → S j k → T i k) : Pattern T (X * Y) := by
  intro i k e
  rw [mul_apply] at e
  obtain ⟨j,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  exact h i j k (hx i j (left_ne_zero_of_mul hn)) (hy j k (right_ne_zero_of_mul hn))

lemma pow_card [DecidableEq J] (hx : Pattern R X)
    (h : ∀ i j k, R i j → R j k → R i k) (hi : ∀ i, ¬ R i i) :
    X ^ Fintype.card J = 0 := by
  classical
  let r (i : J) := Finset.univ.filter (R i)
  have hh : ∀ n : ℕ, Pattern (fun i _ => n ≤ (r i).card) (X^n) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => Nat.zero_le _
    | succ n ih =>
      rw [pow_succ']
      refine hx.mul ih fun i j _ hij hj => lt_of_le_of_lt hj (Finset.card_lt_card ?_)
      refine ⟨?_, fun e => hi j ?_⟩
      · exact fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h i j k hij (Finset.mem_filter.mp hk).2⟩
      · exact (Finset.mem_filter.mp (e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩))).2
  ext i j
  by_contra e
  refine (hh _ i j e).not_gt ?_
  exact Finset.card_lt_card (t := Finset.univ)
    ⟨Finset.subset_univ _, fun hle => hi i (Finset.mem_filter.mp (hle (Finset.mem_univ i))).2⟩

lemma nilpotent [DecidableEq J] (hx : Pattern R X)
    (h : ∀ i j k, R i j → R j k → R i k) (hi : ∀ i, ¬ R i i) :
    IsNilpotent X := ⟨_, hx.pow_card h hi⟩
