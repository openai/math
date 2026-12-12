module
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Register
public import OAI.Analysis.TensorNorm
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Allowed register changes

For matrix sequences to define gates we use an inductive predicate
(`MatrixIso.OK`) rather than a single condition involving singular values of
composites and tensors; the predicate records that the gate is generated
by inexpensive invertible operations and scored diagonals.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Matrix
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

namespace MatrixIso

/-- Logarithmic op-norm cost is at most zero in the limit. -/
def Tight (u : Filter ι) (l : ι → ℝ) {X Y : Frame ι} (M : Mats Y X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, ‖M i‖ ≤ Real.exp (ε / l i)

structure Admissible (u : Filter ι) (X : Frame ι) (s : ∀ i, X i → ℝ) : Prop where
  center : Tendsto (fun i => 𝔼 j, s i j) u (𝓝 0)
  bdd : ∃ C : ℝ, ∀ᶠ i in u, 𝔼 j, (s i j)^2 ≤ C

/-- Positive diagonal matrix sequence with prescribed scores. -/
def expDiag (l : ι → ℝ) (X : Frame ι) (s : ∀ i, X i → ℝ) : Mats X X :=
  fun i => diagonal (fun j => (Real.exp (s i j / l i) : ℂ))

inductive OK (u : Filter ι) (l : ι → ℝ) :
    (X Y : Reg ι) → Mats Y.toFrame X → Mats X.toFrame Y → Prop where
  | tight {X Y : Reg ι} {M : Mats Y.toFrame X.toFrame} {N : Mats X.toFrame Y.toFrame}
    (f : ∀ i, M i * N i = 1) (b : ∀ i, N i * M i = 1)
    (m : Tight u l M) (n : Tight u l N) : OK u l X Y M N
  | diag {X : Reg ι} {s} (h : Admissible u X s) :
      OK u l X X (expDiag l X s) (expDiag l X (-s))
  | seq {X Y Z M N P Q} (a : OK u l X Y M N) (b : OK u l Y Z P Q) :
      OK u l X Z (fun i => P i * M i) (fun i => N i * Q i)

variable {u : Filter ι} {l : ι → ℝ} {X Y Z : Reg ι}

lemma Admissible.neg {X : Frame ι} {s} (h : Admissible u X s) :
    Admissible u X (-s) where
  center := by simpa [Finset.expect_neg_distrib] using h.center.neg
  bdd := by simpa using h.bdd

lemma OK.forward {M N} (h : OK u l X Y M N) (i : ι) : M i * N i = 1 := by
  induction h with
  | tight f => exact f i
  | diag =>
    simp only [expDiag, diagonal_mul_diagonal, Pi.neg_apply, neg_div,
      ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  | @seq X Y Z M N P Q _ _ h g =>
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M i), h, Matrix.one_mul, g]

lemma OK.inv {M N} (h : OK u l X Y M N) : OK u l Y X N M := by
  induction h with
  | tight f b m n => exact .tight b f n m
  | diag a => simpa using OK.diag (l := l) a.neg
  | seq _ _ h g => exact g.seq h

lemma OK.backward {M N} (h : OK u l X Y M N) (i : ι) : N i * M i = 1 :=
  h.inv.forward i

lemma Tight.of_norm_le {A B : Frame ι} {M : Mats A B} (hl : ∀ i, 0 ≤ l i)
    (h : ∀ᶠ i in u, ‖M i‖ ≤ 1) : Tight u l M := fun _ he =>
  h.mono fun i hi => hi.trans (Real.one_le_exp (div_nonneg he.le (hl i)))

lemma Tight.par {A B C D : Frame ι} {M : Mats A B} {N : Mats C D}
    (h : Tight u l M) (g : Tight u l N) :
    Tight u l (X := B.prod D) (Y := A.prod C) (fun i => M i ⊗ₖ N i) := by
  intro ε he
  filter_upwards [h _ (half_pos he), g _ (half_pos he)] with i hi hj
  exact (l2_opNorm_kronecker_le ..).trans ((mul_le_mul hi hj (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, ← add_div, add_halves]))

lemma OK.one (hl : ∀ i, 0 ≤ l i) (X : Reg ι) :
    OK u l X X (fun _ => 1) (fun _ => 1) :=
  let t : Tight u l (X := X) (Y := X) (fun _ => 1) :=
    Tight.of_norm_le hl (.of_forall fun _ => l2_opNorm_one_le)
  .tight (fun _ => Matrix.mul_one _) (fun _ => Matrix.mul_one _) t t

lemma Admissible.fst {s} (h : Admissible u X s) (Z : Reg ι) :
    Admissible u (X.prod Z) (fun i a => s i a.1) := by
  constructor
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.center
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.bdd

lemma OK.par_one {M N} (h : OK u l X Y M N) (hl : ∀ i, 0 ≤ l i) (Z : Reg ι) :
    OK u l (X.prod Z) (Y.prod Z) (fun i => M i ⊗ₖ (1 : Matrix (Z i) _ ℂ))
      (fun i => N i ⊗ₖ (1 : Matrix (Z i) _ ℂ)) := by
  induction h with
  | tight f b m n =>
    have t : Tight u l (X := Z) (Y := Z) (fun _ => 1) :=
      Tight.of_norm_le hl (.of_forall fun _ => l2_opNorm_one_le)
    refine .tight (fun i => ?_) (fun i => ?_) (m.par t) (n.par t)
    · rw [← mul_kronecker_mul, Matrix.mul_one, f, one_kronecker_one]
    · rw [← mul_kronecker_mul, Matrix.mul_one, b, one_kronecker_one]
  | diag a =>
    convert OK.diag (l := l) (a.fst Z) using 1 <;>
      funext i <;>
      rw [expDiag, expDiag, ← diagonal_one, diagonal_kronecker_diagonal] <;> simp
  | seq _ _ h g =>
    simpa only [← mul_kronecker_mul, Matrix.mul_one] using h.seq g

lemma Admissible.snd {s} (h : Admissible u X s) (Z : Reg ι) :
    Admissible u (Z.prod X) (fun i a => s i a.2) := by
  constructor
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.center
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.bdd

lemma OK.one_par {M N} (h : OK u l X Y M N) (hl : ∀ i, 0 ≤ l i) (Z : Reg ι) :
    OK u l (Z.prod X) (Z.prod Y) (fun i => (1 : Matrix (Z i) _ ℂ) ⊗ₖ M i)
      (fun i => (1 : Matrix (Z i) _ ℂ) ⊗ₖ N i) := by
  induction h with
  | tight f b m n =>
    have t : Tight u l (X := Z) (Y := Z) (fun _ => 1) :=
      Tight.of_norm_le hl (.of_forall fun _ => l2_opNorm_one_le)
    refine .tight (fun i => ?_) (fun i => ?_) (t.par m) (t.par n)
    · rw [← mul_kronecker_mul, Matrix.mul_one, f, one_kronecker_one]
    · rw [← mul_kronecker_mul, Matrix.mul_one, b, one_kronecker_one]
  | diag a =>
    convert OK.diag (l := l) (a.snd Z) using 1 <;>
      funext i <;>
      rw [expDiag, expDiag, ← diagonal_one, diagonal_kronecker_diagonal] <;> simp
  | seq _ _ h g =>
    simpa only [← mul_kronecker_mul, Matrix.mul_one] using h.seq g

lemma OK.par {V : Reg ι} {M N P Q} (h : OK u l X Y M N) (g : OK u l Z V P Q)
    (hl : ∀ i, 0 ≤ l i) :
    OK u l (X.prod Z) (Y.prod V) (fun i => M i ⊗ₖ P i) (fun i => N i ⊗ₖ Q i) := by
  simpa only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    using (h.par_one hl Z).seq (g.one_par hl Y)

end MatrixIso
