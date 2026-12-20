module

public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Compare
public import OAI.NumberTheory.RankCircuits.EC.Zeta

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open EC Matrix

variable {ι X : Type*} [Fintype ι] {T : Theta}

private theorem line {d : ℤ} {b : Z} {f : Z → ℂ}
    (hf : T.Sec d b f)
    (v a : ι → ℤ) (P : Pt) (Q : ι → Pt)
    (hP : ∀ t, (v ⬝ᵥ a) • pr t + P = 0 → f t = 0)
    (hQ : ∀ i t, a i • pr t + Q i = 0 → f t = 0) :
    T.Sec (d+d) (b+b) (fun t =>
      f t ^ 2 * (T.zeta ((v ⬝ᵥ a) • pr t + P) -
        ∑ i, (v i : ℂ) * T.zeta (a i • pr t + Q i))) := by
  have h := (hf.withZeta _ _ hP).sub
    (Theta.Mild.sum (s := Finset.univ) fun i _ => (hf.withZeta _ _ (hQ i)).const_mul (v i : ℂ))
  refine (hf.mul (h.sec ?_)).congr ?_
  · intro t
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
      mul_assoc, sub_self]
  · intro t
    by_cases e : f t = 0
    · simp [e]
    rw [T.withZeta_of_ne _ _ _ (mt (hP t) e), sq, mul_assoc,
      mul_sub (f t) (T.zeta _), Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by
      rw [T.withZeta_of_ne _ _ _ (mt (hQ i t) e), mul_left_comm]

variable (T) (v : ι → ℤ) (b : Z)

def defect (y : ι → Z) : ℂ :=
  T.zeta (pr (pair v y) + pr b) - ∑ i, v i * T.zeta (pr (y i) + pr b)

variable {T}

private def Clear (y : ι → Z) :=
  pr (pair v y) + pr b ≠ 0 ∧ ∀ i, pr (y i) + pr b ≠ 0

private theorem sec {D : Matrix ι ι ℤ} {z : ι → Z} {f : (ι → Z) → ℂ}
    (hf : Sec T D z f) (hv : ∀ y, f y ≠ 0 → Clear v b y) :
    Sec T (D+D) (z+z) (fun y => f y ^ 2 * defect T v b y) := by
  intro a y
  have u (t) : pr (pair v (y+tens a t)) + pr b =
      (v ⬝ᵥ a) • pr t + (pr (pair v y) + pr b) := by
    rw [pair_add_right, pair_tens, map_add, map_zsmul, add_comm (pr _), add_assoc]
  have w (t i) : pr ((y+tens a t) i) + pr b =
      a i • pr t + (pr (y i) + pr b) := by
    rw [Pi.add_apply, tens, map_add, map_zsmul, add_comm (pr _), add_assoc]
  rw [add_mulVec, add_dotProduct, pair_add_right, pair_add_left, add_add_add_comm]
  refine (line (hf a y) v a (pr (pair v y)+pr b) (fun i => pr (y i)+pr b) ?_ ?_).congr ?_
  · intro t h; rw [cut]
    apply mul_eq_zero_of_left
    by_contra hn
    exact (hv _ hn).1 ((u _).trans h)
  · intro i t h; rw [cut]
    apply mul_eq_zero_of_left
    by_contra hn
    exact (hv _ hn).2 i ((w _ _).trans h)
  · intro t
    simp only [cut, defect, add_mulVec, pair_add_left, phase.add_left, u, w]
    ring

variable {x : X → ι → Z}

/-- Defect leakage box, stable under adding arbitrary (e.g., unit-making)
scalar constants. -/
theorem below_defect [Finite X] {u w : ι → X → ℂ} (base : BasisPairs T x u w)
    (c : ℂ) (L : ι → ℕ) (small : ∀ i, |v i|+1 ≤ (L i : ℤ))
    (nozero : ∀ s, pr (pair v (x s)) + pr b ≠ 0 ∧ ∀ i, pr (x s i) + pr b ≠ 0) :
    Below (cell (fun s => defect T v b (x s) + c))
      (∏ i, (cell (u i) * cell (w i)) ^ copies L i) := by
  classical
  let D := vecMulVec v v + diagonal (fun _ => (1:ℤ))
  let z := tens v b + fun _ => b
  let f := (fun y => T.psi b (pair v y)) * ∏ i : ι, (fun y => T.psi b (y i))
  have hf : Sec T D z f :=
    ((sec_pull v (T.sec_psi b)).adjust (one_smul _ _) rfl).mul
      (sec_diagonal fun _ => T.sec_psi b)
  have h (y) : f y ≠ 0 ↔ Clear v b y := by
    unfold f
    rw [Pi.mul_apply, Finset.prod_apply, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
    simp [Clear]
  have h₀ : Sec T (D+D) (z+z) (fun y => f y ^ 2) := by
    simp only [sq]
    exact hf.mul hf
  have h₁ := (sec v b hf (fun y => (h y).mp)).add (h₀.smul c)
  refine Below.trans (V := book T x ((2:ℤ) • D) (z+z)) ?_
    (Below.trans ?_ (seed base (copies L)))
  · rw [two_smul, below_cell]
    exact ⟨_, fun s => pow_ne_zero 2 ((h _).mpr (nozero s)), mem_book_of h₀ x,
      mem_book.mpr ⟨_, h₁, funext fun s => by
        rw [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_comm c]⟩⟩
  · have sym : (0-D).IsSymm := by
      refine isSymm_zero.sub (IsSymm.add ?_ (isSymm_diagonal _))
      ext; exact mul_comm _ _
    have g (i j) : |(0-D) i j| ≤ (L i : ℤ) * L j := by
      unfold D
      rw [zero_sub, Matrix.neg_apply, abs_neg, Matrix.add_apply, vecMulVec_apply,
        diagonal_apply]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      apply le_trans _ (mul_le_mul_of_nonneg (small i) (small j)
        (by positivity) (by positivity))
      split <;> norm_num <;> linarith only [abs_nonneg (v i), abs_nonneg (v j)]
    have a := absorb (T := T) (x := x) (z := z+z) (w := 0) L sym g
    rw [smul_zero, zero_add] at a
    exact a

end OAI.NumberTheory.RankCircuits.Spectral.Exterior
