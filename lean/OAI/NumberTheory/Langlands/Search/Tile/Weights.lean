module

public import OAI.NumberTheory.Langlands.Search.Tile.Book
public import OAI.NumberTheory.Langlands.Search.Tile.PathTarget

/-!
# Reading weights

For a leaf and tuple factor we have rank cells of identical size. The scaled
restoration variables are white Gaussian of variance `sand`. Scan readings
sum target cells with the mesh weight; pilot keeps just the cells with initial
first age. A test reading sums cells on that turn and lane marker, with an extra
factor T. Winning tests thereby use a subset of target cells; we compute the
needed covariances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Tile
open Wald
open scoped BigOperators

abbrev Pixel (g n : ℕ) := Factor g n × Cell g n
abbrev Test (g n k : ℕ) := Run.Tests g n k

def sand (g n : ℕ) : ℝ := 2 / second g n / Fintype.card (Pixel g n)

/-- Pilot covariance fraction. -/
def pilotFrac (g n : ℕ) : ℝ := pilotSecond g n / second g n

structure Fine (g n : ℕ) : Prop where
  second_pos : 0 < second g n
  frac : 2 * B n ≤ T g n * pilotFrac g n * (1 / (B n : ℝ) ^ 2)

variable {g n k : ℕ}

lemma Fine.sand_pos (h : Fine g n) : 0 < sand g n := by
  have := h.second_pos
  unfold sand
  positivity

lemma sand_sum (f : Pixel g n → ℝ) :
    sand g n * ∑ e, f e = 2 / second g n * (𝔼 e, f e) := by
  rw [sand, div_eq_mul_inv (2 / _), mul_assoc]
  congr 1
  rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]

def dot (f g' : Pixel g n → ℝ) : ℝ := sand g n * ∑ e, f e * g' e

def spike (s : Win g n) : Pixel g n → ℝ := fun e => weight s e.2
def pilot (s : Win g n) : Pixel g n → ℝ :=
  fun e => mask (Initial (e.2 0).2) * weight s e.2

lemma Fine.spike_dot (h : Fine g n) (s t : Win g n) :
    dot (spike s) (spike t) = overlap g n s t := by
  rw [dot, sand_sum, avg_prod]
  unfold spike
  dsimp only
  rw [Fintype.expect_const, weight_overlap]
  have := h.second_pos
  field_simp

lemma dot_pilot (s t : Win g n) :
    dot (spike s) (pilot t) = pilotFrac g n * overlap g n s t := by
  rw [dot, sand_sum, avg_prod]
  unfold spike pilot
  dsimp only
  rw [Fintype.expect_const, pilot_overlap, pilotFrac]
  ring

lemma Fine.pilot_le (h : Fine g n) (s : Win g n) :
    dot (pilot s) (pilot s) ≤ 2 := by
  have e : dot (pilot s) (pilot s) = dot (spike s) (pilot s) := by
    unfold dot
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [pilot, spike, mul_mul_mul_comm, mask_mul_self]
    ring
  rw [e, dot_pilot, overlap_self, mul_one, pilotFrac]
  exact (div_le_one_of_le₀ (pilotSecond_le ..) h.second_pos.le).trans (by norm_num)

namespace Kits
variable (K : Kits g n k) (b : Bin n)

/-- Pixel active at this test. -/
def Active (j : Test g n k) (e : Pixel g n) : Prop :=
  e.1.1 = j.2 ∧ (K j.1.1).Mark (Book.dock j.1.2 e.1.2) b e.2

def marker (j : Test g n k) : Pixel g n → ℝ :=
  fun e => mask (K.Active b j e) * (T g n * ψ e.2)

/-- Sum of test variances over positions before normalizing. -/
def content (a : Ax g) (j : Fin (k+1)) (x : Cell g n) : ℝ :=
  ∑ o, mask ((K a).Mark (j,o) b x) * ψ x ^ 2

def var (a : Ax g) (i : Lane g n k) : ℝ :=
  2 / second g n / T g n * (𝔼 x, K.content b a i.1.castSucc x)

lemma var_zero (b' : Bin n) : K.var b 0 = K.var b' 0 := by
  have h (d x) : (K 0).Mark d b x ↔ (K 0).Mark d b' x :=
    Kit.mark_congr _ d (by simp)
  funext i
  simp only [var, content, h]

lemma marker_zero {j : Test g n k} {e} (he : ¬ K.Active b j e) : K.marker b j e = 0 := by
  simp [marker, he]

lemma marker_self (j : Test g n k) :
    dot (K.marker b j) (K.marker b j) = K.var b j.1.1 j.1.2 := by
  let a := j.1.1
  let i := j.1.2
  have sum (x) :
      ∑ f, K.marker b j (f,x) * K.marker b j (f,x) =
        (T g n : ℝ)^2 * K.content b a i.1.castSucc x := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem j.2 (Finset.mem_univ _)]

    · rw [content, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft i.2.2) _ _ fun o => ?_
      rw [marker, mul_mul_mul_comm, mask_mul_self]
      simp only [Active, true_and, Book.dock, a, i, Equiv.coe_addLeft]
      ring
    · intro t _ h
      exact Finset.sum_eq_zero fun _ _ => by rw [marker_zero, zero_mul]; exact fun e => h e.1
  rw [dot, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [sum]
  rw [← Finset.mul_sum, sand, Fintype.card_prod, factor_card, Nat.cast_mul, Nat.cast_pow,
    var, Fintype.expect_eq_sum_div_card]
  have := T_pos' g n
  unfold a i
  field_simp

/-! Only kit validity (not world geometry) is needed for probabilistic coverage. -/

def Ready (c : ℝ) : Prop := ∀ a, (K a).OK c

namespace Ready
variable {K b} {c : ℝ} (h : K.Ready c)
include h

lemma agree {j j' : Test g n k} {e}
    (he : K.Active b j e) (he' : K.Active b j' e) :
    j.1.1 = j'.1.1 ∧ j.2 = j'.2 := by
  refine ⟨?_, he.1.symm.trans he'.1⟩
  rcases lt_trichotomy j.1.1 j'.1.1 with hlt | hq | hgt
  · exact ((he'.2.1 _ hlt).1 ((h _).initial he.2)).elim
  · exact hq
  · exact ((he.2.1 _ hgt).1 ((h _).initial he'.2)).elim

lemma ortho {j j' : Test g n k} (hne : ¬(j.1.1 = j'.1.1 ∧ j.2 = j'.2)) :
    dot (K.marker b j) (K.marker b j') = 0 := by
  unfold dot
  rw [Finset.sum_eq_zero, mul_zero]
  intro e _
  by_cases he : K.Active b j e
  · rw [marker_zero _ _ (j := j') (fun he' => hne (h.agree he he')), mul_zero]
  · rw [marker_zero _ _ he, zero_mul]

lemma covariance (j : Test g n k) (u) :
    dot (spike (b,u)) (K.marker b j) = K.var b j.1.1 j.1.2 / T g n := by
  rw [← marker_self, eq_div_iff (T_pos' g n).ne', dot, dot, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_

  by_cases he : K.Active b j e
  · rw [spike, weight, mask_pos ((h _).swath (b,u) he.2), marker, mask_pos he]
    ring
  · rw [marker_zero _ _ he, mul_zero, zero_mul, zero_mul]

end Ready
end Kits
end OAI.NumberTheory.Langlands.Search.Tile
