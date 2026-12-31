module

public import OAI.NumberTheory.Langlands.GM.Pattern
public import OAI.NumberTheory.Langlands.GM.Lie

/-!
# Triangular matrix helpers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


variable {X Y : Matrix ι ι ℂ} {R : ι → ι → Prop}

open NormedSpace
open scoped Matrix.Norms.Operator

lemma Pattern.mul_one (hx : Pattern R (X-1)) (hy : Pattern R (Y-1))
    (ht : ∀ i j k, R i j → R j k → R i k) : Pattern R (X*Y-1) := by
  rw [show X*Y-1 = (X-1)*(Y-1)+(X-1)+(Y-1) by simp [sub_mul, mul_sub]]
  exact ((hx.mul hy ht).add hx).add hy

lemma Pattern.exp_one (hx : Pattern R X)
    (ht : ∀ i j k, R i j → R j k → R i k) : Pattern R (exp X - 1) := by
  have hp (n : ℕ) : Pattern R (X ^ (n+1)) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ]; exact ih.mul hx ht
  let f (n : ℕ) := (n.factorial : ℂ)⁻¹ • X ^ n
  have hs : HasSum (fun n => f (n+1)) (exp X - 1) := by
    apply (hasSum_nat_add_iff 1).mpr
    simpa [f,expSeries_apply_eq] using! expSeries_hasSum_exp (𝕂 := ℂ) X
  exact (patternSpace R).closed_of_finiteDimensional.mem_of_tendsto hs
    (Filter.Eventually.of_forall fun s => (patternSpace R).sum_mem (fun n _ => (hp n).smul _))

omit [Fintype ι] in
lemma Pattern.plus (hx : Pattern R (X-1)) : Pattern (fun i j => i = j ∨ R i j) X := by
  intro i j h
  by_cases e : i = j
  · exact .inl e
  exact .inr (hx i j (by simpa [one_apply,e]))

omit [Fintype ι] in
lemma Pattern.diag_one (hx : Pattern R (X-1)) (i) (h : ¬R i i) : X i i = 1 :=
  sub_eq_zero.mp (by simpa using not_ne_iff.mp (mt (hx i i) h))

lemma Pattern.det_one {f : ι → ℚ} (hx : Pattern (fun i j => f j < f i) (X-1)) :
    X.det = 1 := by
  rw [det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [fun i => hx.diag_one i (lt_irrefl _)]
  · intro σ _ hn
    suffices ∏ i, X (σ i) i = 0 by rw [this, smul_zero]
    by_contra he
    have hh (i) := hx.plus (σ i) i (Finset.prod_ne_zero_iff.mp he i (Finset.mem_univ _))
    have : (∑ i, f i) < ∑ i, f (σ i) := by
      apply Finset.sum_lt_sum (fun i _ => (hh i).elim (fun h => by rw [h]) le_of_lt)
      by_contra! h
      exact hn (Equiv.ext fun i => (hh i).resolve_right (h i (Finset.mem_univ _)).not_gt)
    exact this.ne' (Equiv.sum_comp σ f)
  · simp

def block (s : Finset ι) (X : A) : Matrix s s ℂ :=
  X.submatrix Subtype.val Subtype.val

omit [Fintype ι] in
lemma block_det_one (s : Finset ι) {f : ι → ℚ}
    (hx : Pattern (fun i j => f j < f i) (X-1)) : (block s X).det = 1 := by
  refine Pattern.det_one (f := fun i : s => f i) ?_
  unfold block
  rw [← submatrix_one _ (Subtype.val_injective (p := fun i => i ∈ s))]
  exact fun i j => hx i j

omit [DecidableEq ι] in
lemma block_mul (s : Finset ι) (X Y : A)
    (hy : Pattern (fun i j => j ∈ s → i ∈ s) Y) :
    block s (X*Y) = block s X * block s Y := by
  ext i j
  simp only [block, submatrix_apply, mul_apply]
  symm
  refine (s.sum_attach (fun k => X i k * Y k j)).trans (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_))
  rw [show Y k j.val = 0 from not_ne_iff.mp (fun h => hk (hy k j h j.prop)), mul_zero]
