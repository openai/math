module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Global
public import OAI.NumberTheory.Transcendence.CurvePeriods.Comparison
public import OAI.NumberTheory.Transcendence.Arith.Place.Infinity

/-!
# The key obstruction, and interface of the reduction

Paper 6. `Key` is used first with trivial comparisons in order to get
algebraic subspace theorems without assuming an algebraic Subspace
Theorem as input. For that purpose, we need it also with the tilt tested
at a *finite* place (but then only with the trivial comparison).

All constants and cutoffs use exponentials with base `e`.
-/

@[expose] public section
noncomputable section

open NumberField Matrix
open Real (exp)
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Transcendence.CurvePeriods

section
variable {n R : Type*}

/-- A square matrix is block-diagonal for a given partition by weights. -/
def RespectsWeight [Zero R] (wt : n → ℝ) (M : Matrix n n R) : Prop :=
  ∀ ⦃i j⦄, wt i ≠ wt j → M i j = 0

namespace RespectsWeight

variable {wt : n → ℝ} {M M' : Matrix n n R}

lemma smul [Zero R] {S : Type*} [Zero S] [SMulWithZero S R]
    (h : RespectsWeight wt M) (s : S) : RespectsWeight wt (s • M) := by
  intro i j hij
  simp only [Matrix.smul_apply, h hij, smul_zero]

lemma mul [Fintype n] [Semiring R] (h : RespectsWeight wt M)
    (h' : RespectsWeight wt M') : RespectsWeight wt (M * M') := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : wt i = wt k
  · rw [h' (hik.symm.trans_ne hij), mul_zero]
  · rw [h hik, zero_mul]

lemma one [DecidableEq n] [Semiring R] : RespectsWeight wt (1 : Matrix n n R) := by
  intro i j hij
  exact one_apply_ne (ne_of_apply_ne _ hij)

lemma inv [Fintype n] [DecidableEq n] [CommRing R] (h : RespectsWeight wt M) :
    RespectsWeight wt M⁻¹ := by
  by_cases hM : IsUnit M
  · let := hM.invertible
    intro i j hij
    rcases hij.lt_or_gt with lt | gt
    · have tri : M.BlockTriangular (fun k ↦ -wt k) :=
        fun _ _ hlt ↦ h (neg_lt_neg_iff.mp hlt).ne
      exact blockTriangular_inv_of_blockTriangular tri (neg_lt_neg lt)
    · have tri : M.BlockTriangular wt := fun _ _ hlt ↦ h hlt.ne'
      exact blockTriangular_inv_of_blockTriangular tri gt
  · rw [nonsing_inv_eq_ringInverse, Ring.inverse_non_unit M hM]
    exact fun _ _ _ ↦ rfl

end RespectsWeight
end

variable {K : Type} [Field K] [NumberField K]
variable {n : Type} [Fintype n] [DecidableEq n]

/-- We only need the restricted version of def:betti where the finite
bases are rational and work as weight-block bases also on the Betti side.
At such a finite place we require the comparison (at every archimedean
place) to respect that grading; see `compat`. -/
structure Betti (S : Marks K) (cmp : Comparison K n) where
  r : S → Matrix n n ℚ
  unit (u) : IsUnit (r u)
  wt : S → n → ℝ
  compat (p : S.finite) (v : InfinitePlace K) :
    RespectsWeight (wt (S.fin p))
      ((r (S.fin p)).map (algebraMap ℚ ℂ) * (cmp.mat v)ᵀ *
        ((r (S.fin p)).map (algebraMap ℚ ℂ))⁻¹)

variable {S : Marks K} {cmp : Comparison K n}

namespace Betti

variable (i : RootI K) (B : Betti S cmp)

/-- Rational change of basis times transposed comparison. -/
def chart (v : InfinitePlace K) (u : S) : Matrix n n ℂ :=
  (B.r u).map (algebraMap ℚ ℂ) * (cmp.mat v)ᵀ

lemma unit_r_map (u : S) (F : Type*) [Semiring F] [Algebra ℚ F] :
    IsUnit ((B.r u).map (algebraMap ℚ F)) :=
  (B.unit u).map (algebraMap ℚ F).mapMatrix

lemma unit_chart (v : InfinitePlace K) (u : S) : IsUnit (B.chart v u) :=
  (B.unit_r_map u ℂ).mul (by rw [isUnit_transpose]; exact cmp.unit v)

def test : ∀ u : S, Matrix n n u.val.Completion :=
  S.elim (fun v ↦ (B.chart v (S.inf v)).map (i.equiv v).symm)
    (fun p ↦ (B.r (S.fin p)).map (algebraMap ℚ _))

lemma test_inf (v : InfinitePlace K) :
    B.test i (S.inf v) = (B.chart v (S.inf v)).map (i.equiv v).symm := rfl

lemma test_fin (p : S.finite) :
    B.test i (S.fin p) = (B.r (S.fin p)).map (algebraMap ℚ _) := rfl

lemma unit_test : ∀ u : S, IsUnit (B.test i u) :=
  S.elim (fun v ↦ (B.unit_chart v _).map (i.equiv v).symm.toRingHom.mapMatrix)
    (fun _ ↦ B.unit_r_map _ _)

/-- Associated system of weighted tests. -/
def system : BasisSystem S n where
  matrix := B.test i
  wt := B.wt
  li u := linearIndependent_rows_of_isUnit (B.unit_test i u)

/-- Base-field version corresponding to a finite test. -/
def finiteTest (p : S.finite) : Matrix n n K :=
  (B.r (S.fin p)).map (algebraMap ℚ K)

lemma unit_finiteTest (p : S.finite) : IsUnit (B.finiteTest p) := B.unit_r_map _ _

lemma map_finiteTest (p : S.finite) {R : Type*} [Field R] [CharZero R] (f : K →+* R) :
    (B.finiteTest p).map f = (B.r (S.fin p)).map (algebraMap ℚ R) := by
  ext
  exact map_ratCast f _

lemma map_finiteTest_test (p : S.finite) :
    (B.finiteTest p).map (algebraMap K _) = B.test i (S.fin p) :=
  B.map_finiteTest p _

lemma map_test_inf (v : InfinitePlace K) :
    (B.test i (S.inf v)).map (i.equiv v) = B.chart v (S.inf v) := by
  ext
  exact RingEquiv.apply_symm_apply _ _

/-- Apply test rows to a square matrix. -/
def eval (u : S) (X : Matrix n n K) : Matrix n n u.val.Completion :=
  B.test i u * X.map (algebraMap K _)

lemma unit_eval (u : S) {X : Matrix n n K} (h : IsUnit X) : IsUnit (B.eval i u X) :=
  (B.unit_test i u).mul (h.map (algebraMap K _).mapMatrix)

lemma eval_inf (v : InfinitePlace K) (X : Matrix n n K) :
    (B.eval i (S.inf v) X).map (i.equiv v) =
      B.chart v (S.inf v) * X.map (i.embedding v) := by
  refine Eq.trans Matrix.map_mul ?_
  exact congrArg (· * X.map (i.embedding v)) (B.map_test_inf i v)

lemma eval_fin (p : S.finite) (X : Matrix n n K) :
    B.eval i (S.fin p) X = (B.finiteTest p * X).map (algebraMap K _) := by
  rw [eval, Matrix.map_mul, B.map_finiteTest_test i]

lemma norm_eval_inf (v : InfinitePlace K) (X : Matrix n n K) (j k : n) :
    ‖B.eval i (S.inf v) X j k‖ =
      ‖(B.chart v (S.inf v) * X.map (i.embedding v)) j k‖ := by
  rw [← eval_inf]
  exact (i.norm_equiv v _).symm

lemma norm_eval_fin (p : S.finite) (X : Matrix n n K) (j k : n) :
    ‖B.eval i (S.fin p) X j k‖ = p.val.abv ((B.finiteTest p * X) j k) := by
  rewrite [eval_fin, Matrix.map_apply, Place.norm_algebraMap]
  rfl

end Betti

/-- Data apart from the small vectors, in a would-be counterexample to
the key obstruction. The star is the archimedean place used for high
jets. In the main application this is also where the tilt is measured;
otherwise the comparison is trivial and tilt can be measured at a
finite place. -/
structure KeyData (_i : RootI K) (cmp : Comparison K n) (S : Marks K)
    extends Betti S cmp where
  κ : ℝ
  κ_pos : 0 < κ
  mean (u) : κ * Fintype.card n ≤ ∑ j, wt u j
  tilt : S
  star : InfinitePlace K
  tilt_case : tilt = S.inf star ∨ (cmp = 1 ∧ ∃ p, tilt = S.fin p)
  k : n
  y : n
  z : n
  yz : y ≠ z
  a : ℝ
  A : ℝ
  a_pos : 0 < a
  A_pos : 0 < A

namespace KeyData

variable {i : RootI K} (D : KeyData i cmp S)

/-- High and low charts. `H` is an integer scalar typically used to
clear denominators on lifting a basis. `L` clears denominators in the
other direction for all the low charts. -/
def High (H : ℕ) : Matrix n n ℂ :=
  (H : ℂ) • D.chart D.star D.tilt

def Low (L : ℕ) (t : InfinitePlace K × S) : Matrix n n ℂ :=
  (L : ℂ)⁻¹ • D.chart t.1 t.2

lemma unit_High {H : ℕ} (hH : 0 < H) : IsUnit (D.High H) := by
  rw [High, Algebra.smul_def]
  have h : IsUnit (H : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hH.ne')
  exact (h.map _).mul (D.unit_chart _ _)

lemma unit_Low {L : ℕ} (hL : 0 < L) (t : InfinitePlace K × S) : IsUnit (D.Low L t) := by
  rw [Low, Algebra.smul_def]
  have h : IsUnit (L : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hL.ne')
  exact (h.inv.map _).mul (D.unit_chart _ _)

/-- Low finite views differ from the rational test coordinates by a
matrix preserving weights. -/
lemma Low_compat (L : ℕ) (v : InfinitePlace K) (p : S.finite) :
    RespectsWeight (D.wt (S.fin p))
      (D.Low L (v, S.fin p) * ((D.finiteTest p).map (i.embedding v))⁻¹) := by
  rw [Low, smul_mul_assoc, D.map_finiteTest]
  exact (D.compat p v).smul _

include D in
lemma card_pos : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨D.k⟩

/-- Absolute values of coefficients of the hyperplane equation in test
coordinates, in the normalization given by a completing vector. -/
def tiltAbs (X : Matrix n n K) (j : n) : ℝ :=
  ‖(D.eval i D.tilt X)⁻¹ D.k j‖

/-- A sample of the small vectors: they are columns, completed in slot
`k` to a basis. For convenience, we ask for coarse bounds on the basis
and its inverse. The last clauses encode the tilt between two positive
exponential rates, recalling that only the ratios of the coefficients
of a hyperplane equation matter. -/
structure Sample (w : ℕ) (X : Matrix n n K) : Prop where
  pos : 0 < w
  unit : IsUnit X
  integral {v : Place K} : v ∉ S → ∀ j k, v.abv (X j k) ≤ 1
  small (u : S) (j k) : k ≠ D.k → ‖D.eval i u X j k‖ ≤ exp (-D.wt u j * w)
  eval_le (u : S) (j k) : ‖D.eval i u X j k‖ ≤ exp (D.A * w)
  bound (u : S) (j k) : u.val.abv (X j k) ≤ exp (D.A * w)
  bound_inv (u : S) (j k) : u.val.abv (X⁻¹ j k) ≤ exp (D.A * w)
  tilt_max (j) : D.tiltAbs X j ≤ D.tiltAbs X D.z
  tilt_pos : 0 < D.tiltAbs X D.z
  tilt_lo : exp (-D.A * w) ≤ D.tiltAbs X D.y / D.tiltAbs X D.z
  tilt_hi : D.tiltAbs X D.y / D.tiltAbs X D.z ≤ exp (-D.a * w)

def Unbounded : Prop := ∀ b : ℕ, ∃ w ≥ b, ∃ X, D.Sample w X

lemma Unbounded.spaced {D : KeyData i cmp S} (h : D.Unbounded) (m : ℕ) (B : ℝ) :
    ∃ (w : Fin m → ℕ) (X : Fin m → Matrix n n K),
      (∀ j, D.Sample (w j) (X j)) ∧ (∀ j, B ≤ w j) ∧
      ∀ j k, j < k → B * w j ≤ (w k : ℝ) := by
  obtain ⟨b, hb⟩ := exists_nat_gt (max 1 B)
  obtain ⟨hb1, hbB⟩ := max_lt_iff.mp hb
  have hb1' : 1 ≤ b := by exact_mod_cast hb1.le
  choose W hW hX using h
  let w : ℕ → ℕ := Nat.rec (W b) (fun _ k ↦ W (b*k))
  have nxt j : b * w j ≤ w (j+1) := hW _
  have mono : Monotone w :=
    monotone_nat_of_le_succ (fun j ↦ le_trans (Nat.le_mul_of_pos_left _ hb1') (nxt j))
  have H (j : Fin m) : ∃ X, D.Sample (w j) X := by
    cases j.val with
    | zero => exact hX b
    | succ _ => exact hX _
  choose X hX using H
  refine ⟨fun j ↦ w j, X, hX, fun j ↦ hbB.le.trans ?_, ?_⟩
  · exact_mod_cast le_trans (hW b) (mono (Nat.zero_le j.val))
  · intro j k hjk
    refine le_trans (mul_le_mul_of_nonneg_right hbB.le (Nat.cast_nonneg _)) ?_
    exact_mod_cast (nxt j.val).trans (mono (show j.val + 1 ≤ k.val from hjk))

def HighX (H : ℕ) (X : Matrix n n K) : Matrix n n ℂ :=
  D.High H * X.map (i.embedding D.star)

variable {D} {w : ℕ} {X : Matrix n n K}

lemma Sample.unit_HighX (h : D.Sample w X) {H : ℕ} (hH : 0 < H) :
    IsUnit (D.HighX H X) :=
  (D.unit_High hH).mul (h.unit.map (i.embedding D.star).mapMatrix)

end KeyData

lemma map_matrix_inv {F L : Type*} [Field F] [Field L] (f : F →+* L) (A : Matrix n n F) :
    A⁻¹.map f = (A.map f)⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
      ← RingHom.mapMatrix_apply f A, ← f.map_det, ← f.map_adjugate, ← map_inv₀]
  ext
  exact map_mul f _ _

namespace KeyData

variable {i : RootI K} (D : KeyData i cmp S)

lemma high_bound (H : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w X}, D.Sample w X → ∀ j k,
      ‖D.HighX H X j k‖ ≤ exp (C * w) ∧ ‖(D.HighX H X)⁻¹ j k‖ ≤ exp (C * w) := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun j ↦
    max (∑ t, ‖D.High H j t‖) (∑ t, ‖(D.High H)⁻¹ t j‖)
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB D.k)
  refine ⟨B + D.A, add_pos_of_nonneg_of_pos hB0 D.A_pos, ?_⟩
  intro w X hX j k
  have hBw : B ≤ exp (B * w) := by
    have hw : (1 : ℝ) ≤ w := by exact_mod_cast hX.pos
    exact le_trans (le_add_of_le_of_nonneg (le_mul_of_one_le_right hB0 hw) zero_le_one)
      (Real.add_one_le_exp _)
  rw [HighX, add_mul, Real.exp_add]
  constructor
  · rw [Matrix.mul_apply]
    apply le_trans _ (mul_le_mul_of_nonneg_right ((max_le_iff.mp (hB j)).1.trans hBw)
      (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    apply norm_sum_le_of_le
    intro t _
    rw [norm_mul, Matrix.map_apply, i.norm_embedding]
    exact mul_le_mul_of_nonneg_left (hX.bound (S.inf D.star) t k) (norm_nonneg _)
  · rw [Matrix.mul_inv_rev, ← map_matrix_inv, Matrix.mul_apply]
    apply le_trans _ (mul_le_mul_of_nonneg_right ((max_le_iff.mp (hB k)).2.trans hBw)
      (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    apply norm_sum_le_of_le
    intro t _
    rw [norm_mul, Matrix.map_apply, i.norm_embedding, mul_comm]
    exact mul_le_mul_of_nonneg_left (hX.bound_inv (S.inf D.star) j t) (norm_nonneg _)

end KeyData

/-- The key obstruction. -/
def Key (i : RootI K) (cmp : Comparison K n) : Prop :=
  ∀ (S : Marks K) (D : KeyData i cmp S), ¬ D.Unbounded

def BettiConverge (i : RootI K) (S : Marks K) (cmp : Comparison K n) : Prop :=
  ∀ (B : Betti S cmp), (B.system i).toTest.Converges

/-- Reduction from the key obstruction to convergence in the restricted
Betti case. Two versions:

* with trivial comparisons, to obtain algebraic Subspace Theorems;
* with general comparisons given additionally algebraic convergence at
  the same set of places, for use with an algebraic proxy system.

All these assertions are qualitative. -/
class Reduction : Prop where
  trivial {K : Type} [Field K] [NumberField K] (i : RootI K) (S : Marks K)
    (key : ∀ (n : Type) [Fintype n] [DecidableEq n], Key i (1 : Comparison K n))
    (n : Type) [Fintype n] [DecidableEq n] : BettiConverge i S (1 : Comparison K n)
  general {K : Type} [Field K] [NumberField K] (i : RootI K) (S : Marks K) (A : CmpFamily K)
    (key : ∀ (n : Type) [Fintype n] [DecidableEq n] (cmp : Comparison K n),
      A.mem cmp → Key i cmp)
    (proxy : AllConverge (⊥ : LocalCoeff S))
    (n : Type) [Fintype n] [DecidableEq n] (cmp : Comparison K n) :
      A.mem cmp → BettiConverge i S cmp

end OAI.NumberTheory.Transcendence.CurvePeriods
