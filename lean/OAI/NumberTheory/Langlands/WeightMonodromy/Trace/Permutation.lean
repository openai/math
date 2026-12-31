module

public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# From orthogonality to a permutation: elementary Gram algebra

An isometry between two spanning families of vectors takes each coordinate
functional to some column. Assume the support cost of that column (weighted
by squares in a positive vector, itself one of the vectors in the families)
is just the original coordinate's cost, and symmetrically. It follows the
isometry permutes coordinates.

We work directly with the Gram equality. Given a source coordinate i, the
i-th row of the family is realized as a linear combination of the target
rows (column z). The j-th entry of z also equals the i-th entry of the
reverse column for j. Thus if it's nonzero, the support assumption in both
directions identifies the two weights and makes j unique. (Equivalently use
equality in Cauchy-Schwarz as in the manuscript.)
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open Submodule

variable {I J T : Type} [Fintype I] [Fintype J]

private theorem related {a : T → I → ℚ} (ha : span ℚ (Set.range a) = ⊤)
    (b : T → J → ℚ) (x : I → ℚ) :
    ∃ y : J → ℚ, ∀ x' y', (∀ t, a t ⬝ᵥ x' = b t ⬝ᵥ y') → x ⬝ᵥ x' = y ⬝ᵥ y' := by
  have hx : x ∈ span ℚ (Set.range a) := ha.ge mem_top
  induction hx using span_induction with
  | mem _ h =>
      obtain ⟨t, rfl⟩ := h
      exact ⟨b t, fun _ _ h => h t⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hx' =>
      obtain ⟨y, h⟩ := hx
      obtain ⟨y', h'⟩ := hx'
      exact ⟨y + y', fun u v huv => by
        rw [add_dotProduct, add_dotProduct, h u v huv, h' u v huv]⟩
  | smul r _ _ hx =>
      obtain ⟨y, h⟩ := hx
      exact ⟨r • y, fun u v huv => by
        rw [smul_dotProduct, smul_dotProduct, h u v huv]⟩

private theorem column {a : T → I → ℚ} {b : T → J → ℚ} (ha : span ℚ (Set.range a) = ⊤)
    (hg : ∀ t u, a t ⬝ᵥ a u = b t ⬝ᵥ b u) (i : I) :
    ∃ y : J → ℚ, (∀ t, a t i = b t ⬝ᵥ y) ∧
      ∀ x' y', (∀ t, a t ⬝ᵥ x' = b t ⬝ᵥ y') → x' i = y' ⬝ᵥ y := by
  classical
  obtain ⟨y, h⟩ := related ha b (Pi.single i 1)
  simp only [single_dotProduct, one_mul, dotProduct_comm y] at h
  exact ⟨y, fun t => h _ _ (fun u => hg u t), h⟩

public theorem exists_same_row {a : T → I → ℚ} {b : T → J → ℚ}
    (ha : span ℚ (Set.range a) = ⊤) (hb : span ℚ (Set.range b) = ⊤)
    (hg : ∀ t u, a t ⬝ᵥ a u = b t ⬝ᵥ b u)
    {d : I → ℕ} {e : J → ℕ} (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (one : T) (had : ∀ i, a one i = d i) (hbe : ∀ j, b one j = e j)
    (ab : ∀ i y, (∀ t, a t i = b t ⬝ᵥ y) →
      d i ^ 2 = ∑ j : {j // y j ≠ 0}, e j ^ 2)
    (ba : ∀ j x, (∀ t, b t j = a t ⬝ᵥ x) →
      e j ^ 2 = ∑ i : {i // x i ≠ 0}, d i ^ 2)
    (i : I) : ∃ j, ∀ t, a t i = b t j := by
  classical
  obtain ⟨y, hy, hy'⟩ := column ha hg i
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    have : y = 0 := funext h
    have hh := hy one
    rw [had, this, dotProduct_zero] at hh
    exact Nat.cast_ne_zero.mpr (hd i).ne' hh
  obtain ⟨x, hx, _⟩ := column hb (fun t u => (hg t u).symm) j
  have hij : x i = y j := by
    simpa using hy' x (Pi.single j 1) (fun t => by rw [dotProduct_single, mul_one, hx])
  have hcost : d i ^ 2 ≤ e j ^ 2 := by
    rw [ba j x hx]
    exact Finset.single_le_sum (f := fun k : {k // x k ≠ 0} => d k ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i, hij.symm ▸ hj⟩)
  have hab := ab i y hy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : {k // y k ≠ 0}))] at hab
  dsimp at hab
  rw [hab] at hcost
  have hzero := (show ∀ {m n : ℕ}, m + n ≤ m → n = 0 by omega) hcost
  rw [hzero, add_zero, Nat.pow_left_inj (by decide : 2 ≠ 0)] at hab
  have hz k (hk : k ≠ j) : y k = 0 := by
    by_contra h
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hzero
      ⟨k, h⟩ (Finset.mem_erase.mpr ⟨fun heq => hk (congrArg Subtype.val heq), Finset.mem_univ _⟩)
    exact pow_ne_zero _ (he k).ne' hsum
  have hh t : a t i = b t j * y j := by
    rw [hy, dotProduct]
    exact Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (fun k _ hk => by rw [hz k hk, mul_zero])
  have hone : y j = 1 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr (he j).ne')
    rw [mul_one, ← hbe, ← hh, hbe, had, hab]
  exact ⟨j, fun t => by rw [hh, hone, mul_one]⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
