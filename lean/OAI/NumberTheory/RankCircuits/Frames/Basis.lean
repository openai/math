module

public import OAI.NumberTheory.RankCircuits.Frames.Packing
import OAI.NumberTheory.RankCircuits.Frames.Split
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

theorem trace_gram (g : GL n ℝ) : (gram g).mat.trace = ‖g.val‖^2 := by
  rw [mat_gram, trace_mul_comm, frob_sq_trace]

theorem trace_inv_gram (g : GL n ℝ) : (gram g)⁻¹.mat.trace = ‖g⁻¹.val‖^2 := by
  rw [inv_gram, trace_gram, val_star, frobenius_norm_transpose]

theorem trace_pull_le (p : SPD n) (h : GL n ℝ) :
    (p.pull h).mat.trace ≤ p.mat.trace * ‖h.val‖^2 := by
  obtain ⟨g,(rfl : p = gram g)⟩ := exists_pull_one p
  rw [pull_gram, trace_gram, trace_gram, Units.val_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul ..) _

omit [DecidableEq n] in
theorem trace_nonneg (p : SPD n) : 0 ≤ p.mat.trace :=
  p.posDef.posSemidef.trace_nonneg

private def Good (n : Type*) [Fintype n] [DecidableEq n] (B : ℝ) : Prop :=
  ∀ E : SPD n, ∃ k, minSq E⁻¹ * (E.pull (zg k)).mat.trace ≤ B ∧
    minSq E * (E.pull (zg k))⁻¹.mat.trace ≤ B

theorem frob_sq_le_of_entry (A : Matrix n n ℝ) (h : ∀ i j, |A i j| ≤ 1) :
    ‖A‖^2 ≤ (Fintype.card n : ℝ)^2 := by
  rw [frob_sq]
  calc
    _ ≤ ∑ _ : n, ∑ _ : n, (1:ℝ)^2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
    _ = _ := by simp [sq]

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem upper_bounds {D : ℝ} (hD : (Fintype.card (n ⊕ m) : ℝ) ≤ D)
    (p : SPD n) (q : SPD m) (C : Matrix n m ℝ) (hC : ∀ i j, |C i j| ≤ 1) :
    (p.upper q C).mat.trace ≤ (p.mat.trace + q.mat.trace) * D^2 ∧
    (p.upper q C)⁻¹.mat.trace ≤ (p⁻¹.mat.trace + q⁻¹.mat.trace) * D^2 := by
  have f (C : Matrix n m ℝ) (h : ∀ i j, |C i j| ≤ 1) : ‖(upperGL C).val‖^2 ≤ D^2 := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hD _)
    rw [val_upperGL]
    apply frob_sq_le_of_entry
    rintro (i|i) (j|j) <;> simp [h, Matrix.one_apply] <;> split <;> simp
  have t (p : SPD n) (q : SPD m) : p.mat.trace + q.mat.trace = (p.block q).mat.trace := by
    simp [mat_block, trace]
  rw [upper, inv_pull, inv_block, inv_upperGL, t, t]
  constructor
  · exact (trace_pull_le ..).trans (mul_le_mul_of_nonneg_left (f C hC) (trace_nonneg _))
  · apply (trace_pull_le ..).trans
    apply mul_le_mul_of_nonneg_left _ (trace_nonneg _)
    rw [val_star, frobenius_norm_transpose]
    exact f _ (by simpa)

private theorem combine {D B x r s u v t : ℝ} (hx : 0 ≤ x)
    (ha : x ≤ 4 * D^2 * r) (hb : x ≤ 4 * D^2 * s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : r*u ≤ B) (k : s*v ≤ B)
    (ht : t ≤ (u+v)*D^2) :
    x*t ≤ (8 * D^4)*B := by
  have a := mul_le_mul_of_nonneg_right ha hu
  have b := mul_le_mul_of_nonneg_right hb hv
  have c := add_le_add h k
  calc
    _ ≤ x*((u+v)*D^2) := mul_le_mul_of_nonneg_left ht hx
    _ ≤ _ := by
      have d := mul_le_mul_of_nonneg_right (add_le_add a b) (sq_nonneg D)
      have e := mul_le_mul_of_nonneg_right c (show 0 ≤ D^4 by positivity)
      linear_combination d + 4*e

variable [Nonempty n] [Nonempty m]

private theorem good_sum {D B : ℝ} (h1 : 1 ≤ D) (hD : (Fintype.card (n ⊕ m) : ℝ) ≤ D)
    (hn : Good n B) (hm : Good m B) :
    Good (n ⊕ m) ((8 * D^4)*B) := by
  intro E
  obtain ⟨l,hl⟩ := exists_smallFirst E
  obtain ⟨p,q,C,he⟩ := exists_upper (E.pull (zg l))
  rw [he] at hl
  obtain ⟨hpa,hqa,hqb,hpb⟩ := minSq_upper_bounds p q C hl
  obtain ⟨a,ap,ap'⟩ := hn p
  obtain ⟨b,bq,bq'⟩ := hm q
  let F := (zg a)⁻¹.val * C * (zg b).val
  let Z := Matrix.of fun i j => -round (F i j)
  have small (i) (j) : |(F+zm Z) i j| ≤ 1 := by
    simp [Z, ← sub_eq_add_neg]
    exact (abs_sub_round _).trans (by norm_num)
  obtain ⟨t,u⟩ := upper_bounds hD (p.pull (zg a)) (q.pull (zg b)) _ small
  refine ⟨l * glBlock a b * upperGL Z, ?_⟩
  rw [← minSq_inv_pull_zg E l, ← minSq_pull_zg E l, map_mul, map_mul, ← pull_pull, ← pull_pull,
    he, zg_glBlock, zg_upperGL, pull_upper_block, pull_upper_upper]
  rw [Fintype.card_sum, Nat.cast_add] at hD
  have dn := le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hD
  have dm := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hD
  have one : 1 ≤ 4 * D^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h1)
  constructor
  · refine combine (minSq_pos _).le (hpb.trans ?_) (hqa.trans ?_)
      (trace_nonneg _) (trace_nonneg _) ap bq t
    · apply mul_le_mul_of_nonneg_right _ (minSq_pos _).le
      gcongr
    · exact le_mul_of_one_le_left (minSq_pos _).le one
  · refine combine (minSq_pos _).le (hpa.trans ?_) (hqb.trans ?_)
      (trace_nonneg _) (trace_nonneg _) ap' bq' u
    · exact le_mul_of_one_le_left (minSq_pos _).le one
    · apply mul_le_mul_of_nonneg_right _ (minSq_pos _).le
      gcongr

omit [Nonempty n] [Nonempty m] [DecidableEq n] [DecidableEq m] in
theorem trace_relabel (p : SPD n) (e : n ≃ m) :
    (p.relabel e).mat.trace = p.mat.trace := by
  simp only [trace, diag_apply, mat_relabel, submatrix_apply]
  rw [← e.sum_comp]; simp

private theorem good_equiv (e : n ≃ m) {B : ℝ} (h : Good m B) : Good n B := by
  intro p
  obtain ⟨k,hk⟩ := h (p.relabel e)
  obtain ⟨j,rfl⟩ := (glReindex e).surjective k
  use j
  simpa only [zg_glReindex, ← relabel_pull, inv_relabel, minSq_relabel, trace_relabel] using hk

omit [Nonempty n] in
private theorem good_unique [Unique n] {B : ℝ} (hb : 1 ≤ B) : Good n B := by
  have bound (p : SPD n) : minSq p⁻¹ * p.mat.trace ≤ B := by
    have k := minSq_le p⁻¹ (x := 1) one_ne_zero
    have e : p⁻¹.mat default default * p.mat default default = 1 := by
      have h : p⁻¹.mat * p.mat = 1 := p.inv_mul_mat
      simpa [Matrix.mul_apply] using congr($h default default)
    calc
      _ ≤ p⁻¹.eval (zv 1) * p.mat.trace := mul_le_mul_of_nonneg_right k (trace_nonneg _)
      _ = 1 := by simpa [trace, eval, dotProduct, mulVec] using e
      _ ≤ _ := hb
  intro p
  use 1
  rw [map_one, pull_one]
  exact ⟨bound p, by simpa using bound p⁻¹⟩

private theorem good_fin (D : ℝ) (hd : 1 ≤ D) (k N : ℕ) (hN : 0 < N)
    (hk : N ≤ 2^k) (hD : (N : ℝ) ≤ D) :
    Good (Fin N) ((8 * D^4)^k) := by
  induction k generalizing N with
  | zero =>
    have e : N = 1 := by rw [pow_zero] at hk; omega
    subst N
    exact good_unique (by simp)
  | succ k ih =>
    by_cases e : N = 1
    · subst N
      exact good_unique (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd)))
    let a := N / 2
    let b := (N+1) / 2
    have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    have : Nonempty (Fin a) := ⟨⟨0,by omega⟩⟩
    have : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
    have size : Fintype.card (Fin a ⊕ Fin b) = N := by simp; omega
    rw [pow_succ] at hk
    apply good_equiv (Fintype.equivFinOfCardEq size).symm
    rw [pow_succ']
    exact good_sum hd (by rw [size]; exact hD)
      (ih a (by omega) (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hD))
      (ih b (by omega) (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hD))

def basisFactor (d : ℕ) : ℝ := (8 * (d:ℝ)^4)^Nat.clog 2 d

theorem one_le_basisFactor {d : ℕ} (hd : 0 < d) : 1 ≤ basisFactor d :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by exact_mod_cast hd)))

theorem basis_spd (p : SPD n) :
    ∃ k, minSq p⁻¹ * (p.pull (zg k)).mat.trace ≤ basisFactor (Fintype.card n) ∧
         minSq p * (p.pull (zg k))⁻¹.mat.trace ≤ basisFactor (Fintype.card n) := by
  have c : 0 < Fintype.card n := Fintype.card_pos
  exact good_equiv (Fintype.equivFin n)
    (good_fin _ (by exact_mod_cast c) _ _ c (Nat.le_pow_clog (by decide) _) le_rfl) p

/-- A unimodular basis change making the sum of squared lengths of the basis vectors
times the squared dual minimum at most `basisFactor n`, and likewise with roles reversed. -/
theorem basis (g : GL n ℝ) :
    ∃ k : GL n ℤ,
      minSq (gram (star g⁻¹)) * ‖(g * zg k).val‖^2 ≤ basisFactor (Fintype.card n) ∧
      minSq (gram g) * ‖(g * zg k)⁻¹.val‖^2 ≤ basisFactor (Fintype.card n) := by
  obtain ⟨k,h,h'⟩ := basis_spd (gram g)
  rw [pull_gram, inv_gram, trace_gram] at h
  rw [pull_gram, trace_inv_gram] at h'
  exact ⟨k,h,h'⟩

end OAI.NumberTheory.RankCircuits.Frames
