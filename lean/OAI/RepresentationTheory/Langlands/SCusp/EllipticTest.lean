module

public import OAI.NumberTheory.Langlands.Uniformizer
public import OAI.NumberTheory.Langlands.Blocks.BlockMatrix
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs
import Mathlib.RingTheory.AdjoinRoot

/-!
# Elliptic linear forms

Trace pairing with a companion matrix for `T^n - ϖ`, trace-adjusted to kill
scalars, detects every conjugate of the radical of every proper parabolic.
This is for the auxiliary construction of supercuspidals in `SCusp`: we use
the resulting `K`-linear form on a small neighborhood of 1 to produce
characters of compact open subgroups useful for `Detector.exists_cuspidal`.
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) K

open Polynomial in
omit [LocalFld K] [IsUltrametricDist K] in
private theorem exists_companion (hn : n ≠ 0) (ϖ : K) : ∃ A : Mat, A ^ n = ϖ • (1 : Mat) := by
  let f := X ^ n - C ϖ
  have hm : f.Monic := monic_X_pow_sub_C _ hn
  have hd : f.natDegree = n := natDegree_X_pow_sub_C
  let x := AdjoinRoot.root f
  have hx : aeval x (X ^ n - C ϖ) = 0 := AdjoinRoot.eval₂_root f
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hx
  let φ := Algebra.leftMulMatrix ((AdjoinRoot.powerBasisAux' hm).reindex (finCongr hd))
  exact ⟨φ x, by rw [← map_pow, hx, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩

private theorem not_triangular (A : Mat) (hA : A ^ n = (uniformizer K : K) • (1 : Mat))
    {a b : ℕ} (h : a+b=n) (ha : 0 < a) (hb : 0 < b) :
    ¬ A.BlockTriangular (Blocks.bin a b h).idx := by
  let s := Blocks.bin a b h
  intro ht
  let B := s.slice A false false
  have hp (m : ℕ) : s.slice (A ^ m) false false = B ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, s.slice_mul_self (ht.pow _) ht, ih, pow_succ]
  have hp' : B ^ n = (uniformizer K : K) • 1 := by
    rw [← hp, hA, ← s.slice_one]
    rfl
  have hd := congrArg Matrix.det hp'
  rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
  have hz : (ordInt B.det) * n = a := by
    have hv := congrArg ordInt hd
    rw [← zpow_natCast, ordInt_zpow, ← zpow_natCast, ordInt_zpow, ordInt_uniformizer,
      mul_one, mul_comm] at hv
    exact hv
  have : (n : ℤ) ∣ a := by rw [← hz]; exact dvd_mul_left _ _
  exact (by omega : ¬ (n : ℤ) ≤ a) (Int.le_of_dvd (by omega) this)

/-- Detect every conjugate proper unipotent radical on some conjugate single root. -/
public theorem exists_elliptic_test (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (n : ℕ) :
    ∃ L : Matrix (Fin n) (Fin n) K →ₗ[K] K, L 1 = 0 ∧
      ∀ a b (h : a+b=n), 0 < a → 0 < b → ∀ (k : MGL n K) (t : K), ∃ i j,
        (Blocks.bin a b h).idx i < (Blocks.bin a b h).idx j ∧
        ∃ x : K, L ((k⁻¹).val * Matrix.single i j x * k.val) = t := by
  by_cases hn : n = 0
  · exact ⟨0, rfl, fun _ _ h ha hb => False.elim (by omega)⟩
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
  obtain ⟨A, hA⟩ := exists_companion hn (uniformizer K : K)
  let L : Matrix (Fin n) (Fin n) K →ₗ[K] K := {
    toFun X := (A * X).trace - (A.trace / n) * X.trace
    map_add' X Y := by simp [mul_add]; abel
    map_smul' c X := by rw [mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul]; simp; ring
  }
  have h1 : L 1 = 0 := by
    change (A * 1).trace - (A.trace / n) * _ = 0
    rw [mul_one, Matrix.trace_one, Fintype.card_fin, div_mul_cancel₀ _ hn', sub_self]
  refine ⟨L, h1, ?_⟩
  intro a b h ha hb k t
  let B := k.val * A * (k⁻¹).val
  have hp : B ^ n = (uniformizer K : K) • 1 := by
    rw [Units.conj_pow k A, hA, mul_smul_comm, mul_one, smul_mul_assoc]
    simp
  have hh := not_triangular B hp h ha hb
  unfold Matrix.BlockTriangular at hh
  push Not at hh
  obtain ⟨j, i, hlt, hne⟩ := hh
  let x := t / B j i
  refine ⟨i, j, hlt, x, ?_⟩
  let X := Matrix.single i j x
  have tr : ((k⁻¹).val * X * k.val).trace = 0 := by
    have : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
    rw [Matrix.trace_mul_cycle]
    simp [X, this]
  change (A * (_ * X * _)).trace - _ * _ = _
  rw [tr, mul_zero, sub_zero, ← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc]
  change (B * Matrix.single _ _ _).trace = _
  rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, smul_eq_mul]
  exact div_mul_cancel₀ _ hne

end OAI.RepresentationTheory.Langlands.SCusp
