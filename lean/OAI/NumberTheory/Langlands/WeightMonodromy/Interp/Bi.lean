module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Separating a trace kernel into two integral direction families

In the p-adic tile argument, the two frames must be built from coefficients
that use the representation linearly over ℤp (for low-cost thermal readings).
Also need them of full rank on both sides, with control after simultaneous
rotation for coupling. Here we arrange this by choosing a factorization of
minimal length over the valuation ring.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Bi

/-- A finite independent family can be tested on as many coordinates.
Laplace induction also over the valuation ring. -/
lemma test_coords {R X : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} {f : Fin n → X → R} (h : LinearIndependent R f) :
    ∃ g : Fin n → X, (Matrix.of fun i j => f j (g i)).det ≠ 0 := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih (h.comp Fin.succ (Fin.succ_injective n))
    let minor (j : Fin (n + 1)) := Matrix.of fun i k => f (j.succAbove k) (g i)
    let c (j : Fin (n + 1)) := (-1) ^ j.val * (minor j).det
    by_contra! bad
    have h0 : c 0 ≠ 0 := by simpa [c, minor] using hg
    refine h0 (Fintype.linearIndependent_iff.mp h c ?_ 0)
    ext x
    let A := Matrix.of fun i j => f j ((Fin.cons x g : Fin (n + 1) → X) i)
    rw [Pi.zero_apply, ← show A.det = 0 from bad _, Matrix.det_succ_row_zero,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul,
      show A.submatrix Fin.succ j.succAbove = minor j from
        Matrix.ext fun i k => by simp [minor, A]]
    exact mul_right_comm ..

variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]

/-- A dependence over the valuation ring has a unit pivot after rescaling. -/
lemma pivot {X : Type} {n : ℕ} {f : Fin (n + 1) → X → R}
    (h : ¬LinearIndependent R f) :
    ∃ (i : Fin (n + 1)) (d : Fin n → R), ∀ x, f i x = ∑ j, d j * f (i.succAbove j) x := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c, hc, k, hk⟩ := h
  obtain ⟨i, hi⟩ := Finset.exists_minimalFor (fun j => Associates.mk (c j)) _
    Finset.univ_nonempty
  have hd j : c i ∣ c j := (ValuationRing.dvd_total ..).elim id fun h =>
    Associates.mk_le_mk_iff_dvd.mp
      (hi.2 (Finset.mem_univ j) (Associates.mk_le_mk_iff_dvd.mpr h))
  choose d e using hd
  have hi : c i ≠ 0 := fun h => hk (by rw [e k, h, zero_mul])
  refine ⟨i, fun j => - d (i.succAbove j), fun x => mul_left_cancel₀ hi ?_⟩
  simp only [Finset.mul_sum, ← mul_assoc, mul_neg, ← e, neg_mul, Finset.sum_neg_distrib]
  rw [eq_neg_iff_add_eq_zero, ← Fin.sum_univ_succAbove (fun j => c j * f j x)]
  simpa using congrFun hc x

section

variable {X ι : Type} [Fintype ι] {n : ℕ}

/-- Contract coefficients against a matrix. -/
def read {S : Type*} [Semiring S] (a b : Matrix ι ι S) : S :=
  ∑ i, ∑ j, a i j * b i j

/-- Factorization into coefficient families. -/
structure Pair (f : X → Matrix ι ι R) (n : ℕ) where
  high : Fin n → Matrix ι ι R
  low : Fin n → Matrix ι ι R
  identity (x y : X) : ∑ j, read (high j) (f x) * read (low j) (f y) = (f x * f y).trace

variable {f : X → Matrix ι ι R}

def Pair.swap (P : Pair f n) : Pair f n where
  high := P.low
  low := P.high
  identity x y := by
    rw [Matrix.trace_mul_comm, ← P.identity]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..

omit [IsDomain R] [ValuationRing R] in
private lemma start (f : X → Matrix ι ι R) : ∃ n, Nonempty (Pair f n) := by
  classical
  let e := (Fintype.equivFin (ι × ι)).symm
  let D (i : ι × ι) : Matrix ι ι R := Matrix.of fun a b => if b = i.2 ∧ a = i.1 then 1 else 0
  have rd i (m : Matrix ι ι R) : read (D i) m = m i.1 i.2 := by
    simp [read, D, ite_and]
  refine ⟨_, ⟨fun j => D (e j), fun j => D (e j).swap, fun x y => ?_⟩⟩
  simp only [rd]
  refine (e.sum_comp fun i => f x i.1 i.2 * f y i.2 i.1).trans ?_
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

def table {Y : Type} (c : Fin n → Matrix ι ι R) (f : Y → Matrix ι ι R)
    (g : Fin n → Y) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => read (c j) (f (g i))

private lemma test_high (P : Pair f n) (h : ∀ m, Pair f m → n ≤ m) :
    ∃ g, (table P.high f g).det ≠ 0 := by
  apply test_coords (f := fun j x => read (P.high j) (f x))
  cases n with
  | zero => exact linearIndependent_empty_type
  | succ n =>
    by_contra dep
    obtain ⟨i, d, hd⟩ := pivot dep
    apply Nat.not_succ_le_self n
    refine h n ⟨fun j => P.high (i.succAbove j),
      fun j => d j • P.low i + P.low (i.succAbove j), fun x y => ?_⟩
    have rule (a : R) (b c : Matrix ι ι R) :
        read (a • b + c) (f y) = a * read b (f y) + read c (f y) := by
      simp [read, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]
    rw [← P.identity, Fin.sum_univ_succAbove _ i, hd,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [rule]; ring

theorem exists_pair (f : X → Matrix ι ι R) :
    ∃ n, ∃ P : Pair f n, (∃ g, (table P.high f g).det ≠ 0) ∧
      (∃ g, (table P.low f g).det ≠ 0) := by
  classical
  obtain ⟨P⟩ := Nat.find_spec (start f)
  have h m (p : Pair f m) := Nat.find_min' (start f) ⟨p⟩
  exact ⟨_, P, test_high P h, test_high P.swap h⟩

variable [Group X] [DecidableEq ι] {ρ : X →* Matrix ι ι R}

omit [IsDomain R] [ValuationRing R] in
lemma det_rotate (P : Pair ρ n) (g t : Fin n → X) (k : X) :
    (table P.high ρ (fun j => k * g j)).det * (table P.low ρ (fun j => t j * k⁻¹)).det =
    (table P.high ρ g).det * (table P.low ρ t).det := by
  rw [← Matrix.det_transpose (table P.low _ _), ← Matrix.det_transpose (table P.low ρ t),
    ← Matrix.det_mul, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [table, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, P.identity]
  rw [← map_mul, mul_assoc, map_mul, Matrix.trace_mul_comm, ← map_mul,
    mul_assoc, inv_mul_cancel_right, map_mul]

end

variable {p : ℕ} [Fact p.Prime]

/-- Goal packaged with uniformity in rotations. -/
structure Factor {X ι : Type} [Group X] [Fintype ι] [DecidableEq ι]
    (ρ : X →* Matrix ι ι ℤ_[p]) where
  n : ℕ
  hn : 0 < n
  pair : Pair ρ n
  h : Fin n → X
  g : Fin n → X
  d : ℕ
  high k : (table pair.high ρ (fun j => k * h j)).det ∣ (p : ℤ_[p]) ^ d
  low k : (table pair.low ρ (fun j => (k * g j)⁻¹)).det ∣ (p : ℤ_[p]) ^ d

theorem nonempty_factor {X ι : Type} [Group X] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (ρ : X →* Matrix ι ι ℤ_[p]) :
    Nonempty (Factor ρ) := by
  obtain ⟨n, P, ⟨h, hh⟩, t, ht⟩ := exists_pair (ρ : X → Matrix ι ι ℤ_[p])
  have hn : 0 < n := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    have e := P.identity 1 1
    rw [map_one, one_mul, Matrix.trace_one, Fin.sum_univ_zero] at e
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) e.symm
  have dvd (a : ℤ_[p]) (ha : a ≠ 0) : a ∣ (p : ℤ_[p]) ^ a.valuation := by
    conv_lhs => rw [PadicInt.unitCoeff_spec ha]
    simp
  have hd := dvd _ (mul_ne_zero hh ht)
  refine ⟨n, hn, P, h, fun j => (t j)⁻¹, _, fun k => dvd_trans ?_ hd,
    fun k => dvd_trans ?_ hd⟩
  · rw [← det_rotate P h t k]
    exact dvd_mul_right ..
  · rw [← det_rotate P h t k]
    simp only [mul_inv_rev, inv_inv]
    exact dvd_mul_left ..

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Bi
