module

public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Buffer

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open EC Matrix

variable {ι X J : Type*} [Fintype ι] {T : Theta}
    {x : X → ι → Z}

/-- Axis probe pair reads, distinct classes. -/
def BasisPairs (T : Theta) (x : X → ι → Z) (a b : ι → X → ℂ) : Prop :=
  ∀ i, ∃ p q : Pencil T,
    p.Reads (fun s => x s i) (a i) ∧
    q.Reads (fun s => x s i) (b i) ∧
    q.label = -p.label ∧
    pr q.label ≠ pr p.label

variable {a b : ι → X → ℂ} (base : BasisPairs T x a b)

include base in
theorem seed [DecidableEq ι] (c : ι → ℕ) :
    Below (book T x (diagonal (fun i => 4 * c i)) 0)
      (∏ i, (cell (a i) * cell (b i)) ^ c i) := by
  refine (Below.of_le book_diagonal).trans (Below.prod fun i _ => ?_)
  obtain ⟨p,q,h₁,h₂,hn,hne⟩ := base i
  have h := h₁.pairs h₂ hne (c i)
  rw [hn, add_neg_cancel, smul_zero] at h
  exact h

variable {v : J → ι → ℤ} {u : J → X → ℂ}

def Tests (T : Theta) (x : X → ι → Z)
    (v : J → ι → ℤ) (u : J → X → ℂ) : Prop :=
  ∀ j, ∃ p : Pencil T, p.Reads (fun s => pair (v j) (x s)) (u j)

private theorem enter [Fintype J] (h : Tests T x v u) :
    ∃ z, Below (∏ j, cell (u j)) (book T x ((2:ℤ) • gram v) z) := by
  choose p hp using h
  rw [gram, Finset.smul_sum]
  exact ⟨_, book_collect fun j _ => (hp j).below.trans (Below.of_le series_le_book)⟩

variable [DecidableEq ι]

include base in
private theorem generate (L : ι → ℕ) (h : Tests T x v u)
    (small : ∀ j i, |v j i| ≤ (L i : ℤ)) (S : Finset J) :
    ∃ z, Below
      (book T x ((2:ℤ) • (∑ j ∈ S, vecMulVec (v j) (v j)) + buffer L) z)
      ((∏ j ∈ S, cell (u j)) * ∏ i, (cell (a i) * cell (b i)) ^ copies L i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, smul_zero, zero_add, Finset.prod_empty, one_mul]
    exact ⟨_, seed base _⟩
  | insert j S hj ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨p,hp⟩ := h j
    rw [Finset.sum_insert hj, smul_add, add_assoc, Finset.prod_insert hj, mul_assoc]
    have e : (∑ k ∈ S, vecMulVec (v k) (v k)) = gram (fun k : S => v k) :=
      (Finset.sum_attach S (fun k => vecMulVec (v k) (v k))).symm
    refine ⟨_, (book_extend hp ?_ ?_).trans ((Below.refl _).mul hz)⟩
    · rw [e]
      exact ((gram_sym _).smul _).add (isSymm_diagonal _)
    · intro w hw
      rw [e, add_mulVec, add_dotProduct, smul_mulVec, smul_dotProduct, smul_eq_mul]
      exact (buffer_deep L _ (small j) w hw).trans_le
        (le_add_of_nonneg_left (mul_nonneg (by decide) (gram_nonneg _ _)))

variable [Fintype J]
include base

/-- Amplification containment when scaled Gram difference is small. -/
theorem compare [Finite X] {K : Type*} [Fintype K]
    {w : K → ι → ℤ} {q : K → X → ℂ}
    (L : ι → ℕ) (h : Tests T x v u) (k : Tests T x w q)
    (gap : ∀ i j, |gram w i j - gram v i j| ≤ (L i : ℤ) * L j)
    (small : ∀ j i, |w j i| ≤ (L i : ℤ)) :
    Below (∏ j, cell (u j))
      ((∏ j, cell (q j)) * ∏ i, (cell (a i) * cell (b i)) ^ copies L i) := by
  obtain ⟨_, hu⟩ := enter h
  obtain ⟨_, hq⟩ := generate base L k small Finset.univ
  exact hu.trans ((absorb L ((gram_sym w).sub (gram_sym v)) gap).trans hq)

/-- Circuit containment when directions together have diagonal Gram. -/
theorem diagonal_compare {q : J → X → ℂ} (c : ι → ℕ)
    (h : ∀ j, ∃ p : Pencil T,
      p.Reads (fun s => pair (v j) (x s)) (u j) ∧
      p.flip.Reads (fun s => pair (v j) (x s)) (q j))
    (diag : gram v = diagonal (fun i => (c i : ℤ))) :
    Below (∏ j, cell (u j) * cell (q j))
      (∏ i, (cell (a i) * cell (b i)) ^ c i) := by
  have e : diagonal (fun i => 4 * (c i : ℤ)) = (4:ℤ) • gram v := by
    rw [diag]
    ext i j
    rw [Matrix.smul_apply, diagonal_apply, diagonal_apply, smul_eq_mul]
    split
    · rfl
    · rw [mul_zero]
  refine Below.trans ?_ (seed base c)
  rw [e, gram, Finset.smul_sum, show (0 : ι → Z) = ∑ _ : J, 0 by simp]
  refine book_collect fun j _ => ?_
  obtain ⟨p,hp,hq⟩ := h j
  refine (hp.below.mul hq.below).trans (Below.of_le ?_)
  refine series_mul.trans ?_
  rw [show p.flip.label = -p.label from rfl, add_neg_cancel, ← tens_zero_right (v j)]
  exact series_le_book

end OAI.NumberTheory.RankCircuits.Spectral.Exterior
