module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Cert
public import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Column
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Strike: exact comparison along a ray, approximate return-plane

The local picture with common predecessor frame P. Write D_i
for expansion by p^(-1) on column i. Compare
* P·D_h
* P·U·D_h with U = I+a w e_h⁎, w_h=0 and w_k a unit

by a link to predecessor and plane frames. Choose adapted coordinates
V (identity with column k replaced by w). Now in P·V coordinates
the initial frames are D_h and T·D_h (up to integral units),
where T = I+a e_k e_h⁎. Compare to identity and T·D_h·D_k.
Thus the first trim has index h, the second k. As T commutes
with D_h·D_k, the map for the square is T⁻¹·D_k⁻¹ with a
single residue pivot in row k: the fee is valuation of a mod p.

But we need plane output frame P·D_h·B·D_h for an integral
unit B specifying the direction at the lower demanded precision.
In mate calculation we can drop the T since it commutes past
both expansions together; then compare (after P·D_h) the frames
V·D_k and B·D_h, using residue closeness of columns k and h.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keep

open Matrix Fr
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "O" => unitBall (Tilt p (Cp p))
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "red" => (WittVector.constantCoeff : A →+* O)
local notation "inc" => algebraMap A R

open MeterTree

variable {h k : ι}

private def slide (hk : h ≠ k) (a : A) : GL ι A where
  val := transvection k h a
  inv := transvection k h (-a)
  val_inv := by rw [transvection_mul_transvection_same _ _ hk.symm]; simp
  inv_val := by rw [transvection_mul_transvection_same _ _ hk.symm]; simp

private lemma coordinates (U : GL ι A) (w : ι → A) (a : A) (hk : h ≠ k)
    (unit : IsUnit (w k)) (zero : w h = 0)
    (shape : ∀ i j, U.val i j = (1 : Matrix ι ι A) i j + if j = h then a * w i else 0) :
    ∃ V : GL ι A, (∀ i, V.val i k = w i) ∧ Commute (D p h) (showMat V) ∧
      U * V = V * slide hk a := by
  have eu := det_updateCol_sum 1 k w
  simp [one_apply] at eu
  obtain ⟨V, ev⟩ := (isUnit_iff_isUnit_det _).mpr
    (eu.symm ▸ unit : IsUnit ((1 : Matrix ι ι A).updateCol k w).det)
  have vc (i) : V.val i k = w i := by simp [ev]
  have vr (j) : V.val h j = if h = j then 1 else 0 := by
    by_cases e : j = k <;> simp [ev, e, zero, hk, one_apply]
  refine ⟨V, vc, ?_, ?_⟩
  · unfold Commute SemiconjBy
    apply Units.ext; ext i j : 2
    rw [Units.val_mul, Units.val_mul, D_val, diagonal_mul, mul_diagonal]
    change _ * inc (V.val i j) = inc (V.val i j) * _
    by_cases e : j = k
    · subst j; by_cases f : i = h <;> simp [hk.symm, f, vc, zero]
    by_cases f : i = j <;> simp [ev, e, one_apply, f]
  · apply Units.ext; ext i j : 1
    change (U.val * V.val) i j = (V.val * transvection k h a) i j
    rw [Matrix.mul_apply]
    simp only [shape, add_mul, one_apply, ite_mul, zero_mul, one_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, vr]
    by_cases e : j = h
    · subst j; simp [mul_transvection_apply_same, vc]
    rw [mul_transvection_apply_of_ne _ _ _ _ e]
    simp [Ne.symm e]

private lemma slide_comm (hk : h ≠ k) (a : A) :
    Commute (showMat (slide hk a)) (D p h * D p k) := by
  apply Units.ext; ext i j : 1
  rw [Units.val_mul, Units.val_mul (D p h * _), Units.val_mul (D p h), D_val, D_val,
    diagonal_mul_diagonal, diagonal_mul, mul_diagonal]
  change inc (transvection k h a i j) * _ = _ * inc (transvection k h a i j)
  rw [mul_comm]
  rcases eq_or_ne i j with rfl|ne
  · rfl
  rw [transvection, Matrix.add_apply, one_apply, ite_eq_right ne, zero_add, single, of_apply]
  by_cases e : k = i ∧ h = j
  · obtain ⟨rfl, rfl⟩ := e
    simp [hk, hk.symm]
  · rw [ite_eq_right e, map_zero, mul_zero, mul_zero]

private lemma trims_D (P : Fr p ι) (h : ι) : Trims h (P * D p h) P := by
  rw [Trims, trimMat, ← D_inv, ← Units.val_mul, mul_inv_cancel_right]

private lemma standard {d e : ℝ} (P : Fr p ι) (hk : h ≠ k) (a : A) (ha : red a ≠ 0) :
    Cert d e 1 (P * D p h) (P * showMat (slide hk a) * D p h)
      P (P * D p h * D p k) 1 (-Real.log ‖red a‖) := by
  let T := slide hk a
  let m := (T⁻¹).val * trimMat p k
  have row (j) : red (m k j) = if j = h then -(red a) else 0 := by
    change red ((transvection k h (-a) * _ : Matrix ι ι A) k j) = _
    rw [trimMat, mul_diagonal, transvection, Matrix.add_apply, single, of_apply, one_apply]
    rcases eq_or_ne j k with rfl|ne
    · rw [ite_eq_left rfl] -- beware first if k=k
      simp only [ite_eq_left, ite_eq_right hk.symm, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]
    rcases eq_or_ne j h with rfl|n
    · rw [ite_eq_right hk.symm, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hk, zero_add, mul_one, map_neg, ite_eq_left rfl]
    simp [n, n.symm, ne.symm]
  have piv : red (m k h) = -(red a) := by simp [row]
  have hd : Trims k (P * D p h * D p k * showMat T) (P * showMat T * D p h) := by
    convert trims_D (P * showMat T * D p h) k using 1
    rw [mul_assoc (P * showMat T), mul_assoc P (showMat T), (slide_comm hk a).eq]
    simp only [mul_assoc, T]
  refine ⟨_, _, _, _, m, .refl _, .refl _, .refl _, (showMat_mate T _).symm, ?_,
    .inr ⟨h, k, trims_D .., hd, fun j ne => by rw [row, ite_eq_right ne], piv.symm ▸ neg_ne_zero.mpr ha,
      rfl, by rw [piv, norm_neg]⟩⟩
  have hm : m.map inc = ((showMat T)⁻¹ * (D p k)⁻¹).val := by
    unfold m
    rw [Matrix.map_mul, Units.val_mul, ← map_inv, D_inv]
    congr 1
    ext i j : 1
    simp [trimMat, diagonal_apply, apply_ite inc]
  rw [hm, one_smul, ← Units.val_mul, ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_right]

lemma strike {d e : ℝ} (P : Fr p ι)
    (U B : GL ι A) (w : ι → A) (a : A) (hk : h ≠ k)
    (unit : IsUnit (w k)) (zero : w h = 0)
    (shape : ∀ i j, U.val i j = (1 : Matrix ι ι A) i j + if j = h then a * w i else 0)
    (ha : red a ≠ 0) (u : Oˣ)
    (small : ∀ i, ‖red (B.val i h) - u.val * red (w i)‖ ≤ Real.exp (-e)) :
    Cert d e 1 (P * D p h) (P * showMat U * D p h)
      P (P * D p h * showMat B * D p h) 1 (-Real.log ‖red a‖) := by
  obtain ⟨V, col, cm, r⟩ := coordinates U w a hk unit zero shape
  apply (standard (P * showMat V) hk a ha).adjust
  · rw [mul_assoc P (showMat V), ← cm.eq, ← mul_assoc]
    exact (showMat_mate ..).symm
  · rw [mul_assoc P (showMat V), ← map_mul, ← r, map_mul,
      ← mul_assoc P, mul_assoc _ (showMat V), ← cm.eq, ← mul_assoc]
    exact (showMat_mate ..).symm
  · exact (showMat_mate ..).symm
  · rw [mul_assoc P (showMat V), ← cm.eq, ← mul_assoc P, mul_assoc, mul_assoc _ (showMat V)]
    apply Mate.left
    exact mate_expansion B V h k u (by simpa only [col] using small)

end OAI.NumberTheory.Langlands.LatticeModifications.Keep
