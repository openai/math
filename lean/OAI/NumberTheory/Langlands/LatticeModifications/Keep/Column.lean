module

public import OAI.NumberTheory.Langlands.Fr.Trace
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
import OAI.NumberTheory.Langlands.Witt.Adic

/-!
# Comparing expansions at two nearby residue lines

If two integral frames have columns close modulo p (up to a
unit), expanding those columns by p^(-1) gives mates through the same
depth. In the matrix converting between the expanded frames, only
entries scaled by p^(-1) are at issue. Small residue of such a
pre-scaled entry means modulo depth it is divisible by p (subtract
the Teichmüller representative, itself invisible at that depth).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keep

open ArithmeticGeometry.Langlands

open Matrix Fr
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "O" => unitBall (Tilt p (Cp p))
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "red" => (WittVector.constantCoeff : A →+* O)
local notation "inc" => algebraMap A R

open FieldSetup.Coil

abbrev piUnit (p : Nat.Primes) : (FrameC p)ˣ := (pTag p).z
lemma pi_val : (piUnit p).val = (p.val : R) := by
  simp [piUnit, pTag]

def D (p : Nat.Primes) (i : ι) : Fr p ι where
  val := diagonal fun j => if j = i then ((piUnit p)⁻¹).val else 1
  inv := diagonal fun j => if j = i then (piUnit p).val else 1
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1
    funext i; split <;> simp only [Units.inv_mul, one_mul]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1
    funext i; split <;> simp only [Units.mul_inv, one_mul]

lemma D_val (i : ι) : (D p i).val =
    diagonal fun j => if j = i then ((piUnit p)⁻¹).val else 1 := rfl
lemma D_inv (i : ι) : ((D p i)⁻¹).val =
    diagonal fun j => if j = i then (p.val : R) else 1 := by rw [← pi_val]; rfl

abbrev showMat : GL ι A →* Fr p ι := GeneralLinearGroup.map inc

variable {d : ℝ}

lemma showMat_mate (g : GL ι A) (X : Fr p ι) :
    Mate d (X * showMat g) X := by
  apply Mate.unit _ X
  rw [mate_one_iff, ← map_inv]
  exact ⟨fun _ _ => isInt_algebraMap _, fun _ _ => isInt_algebraMap _⟩

open Digit
lemma isInt_mul_inv (x : A) (hx : ‖red x‖ ≤ Real.exp (-d)) :
    IsInt d (inc x * ((piUnit p)⁻¹).val) := by
  obtain ⟨y, hy⟩ := Witt.p_dvd_sub x
  refine ⟨y, ?_⟩
  rw [sub_eq_iff_eq_add.mp hy, map_add, map_mul, map_natCast, ← pi_val, add_mul,
    mul_right_comm, Units.mul_inv, one_mul, add_sub_cancel_left]
  apply Ideal.mul_mem_right
  rw [ideal, Witt.Frame.algebraMap_mem_ideal, Witt.teichmuller_mem_bracket, Deep, pRad,
    Real.rpow_def_of_pos (by exact_mod_cast p.property.pos)]
  rw [show Real.log _ * -(d / Digit.logP p) = -d from by
    rw [mul_neg, mul_comm]; exact congrArg Neg.neg (div_mul_cancel₀ _ (logP_pos p).ne')]
  exact hx

lemma mul_small (x : O) {y : O} {c : ℝ} (h : ‖y‖ ≤ c) : ‖x * y‖ ≤ c :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (unitBall.norm_le_one x)).trans h)

private lemma sub_expansion (B V : GL ι A) (h k : ι) (u : O)
    (small : ∀ i, ‖red (B.val i h) - u * red (V.val i k)‖ ≤ Real.exp (-d)) :
    SubAt d (showMat B * D p h) (showMat V * D p k) := by
  have major (i) (ne : i ≠ k) : ‖red ((V⁻¹ * B).val i h)‖ ≤ Real.exp (-d) := by
    rw [← sub_zero (red _), ← show u * red ((V⁻¹ * V).val i k) = 0 from by simp [one_apply, ne]]
    simp only [Units.val_mul, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le ?_
    intro j _
    rw [mul_left_comm u, ← mul_sub]
    exact mul_small _ (small _)
  rw [SubAt, _root_.mul_inv_rev, mul_assoc, ← mul_assoc (showMat V)⁻¹, ← map_inv, ← map_mul]
  intro i j
  rw [Units.val_mul, D_inv, diagonal_mul, Units.val_mul, D_val, mul_diagonal]
  change IsInt d (_ * (inc ((V⁻¹ * B).val i j) * _))
  split
  · split
    · rw [mul_left_comm, ← pi_val, Units.mul_inv, mul_one]
      exact isInt_algebraMap _
    rw [mul_one]; exact (isInt_natCast _).mul (isInt_algebraMap _)
  · rw [one_mul]
    split
    · subst j; exact isInt_mul_inv _ (major i ‹_›)
    rw [mul_one]; exact isInt_algebraMap _

lemma mate_expansion (B V : GL ι A) (h k : ι) (u : Oˣ)
    (small : ∀ i, ‖red (B.val i h) - u.val * red (V.val i k)‖ ≤ Real.exp (-d)) :
    Mate d (showMat B * D p h) (showMat V * D p k) := by
  refine ⟨sub_expansion _ _ _ _ u.val small, sub_expansion _ _ _ _ (u⁻¹).val fun i => ?_⟩
  rw [norm_sub_rev]
  simpa only [mul_sub, ← mul_assoc, Units.inv_mul, one_mul] using mul_small (u⁻¹).val (small i)

end OAI.NumberTheory.Langlands.LatticeModifications.Keep
