module

public import OAI.NumberTheory.Transcendence.Curves.Paths.Matrices
public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import OAI.NumberTheory.Transcendence.Shared.TensorPower
public import Mathlib.Algebra.Group.Pi.Units

/-!
# Matrix conventions for endpoint frames

Reuse `ShiftGE` and `ShiftHomog` for degree inequalities.
For the stronger statement “takes each grade d to itself via x^d,
plus higher”, this file uses `GradedScaling`, like `TriDeg` but over
commutative semirings (with natural number grading).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

/-- Single word space index over the two-letter alphabet. -/
abbrev W (n : ℕ) := Word Bool n

/-- Product frame index. -/
abbrev Ix (n : ℕ) (ι : Type) := ι → W n

/-- Endpoint coordinate index. `(i,false)` source, `(i,true)` target. -/
abbrev Coord (ι : Type) := ι × Bool

section
variable {n : ℕ} {ι : Type}

def len (w : W n) : ℕ := w.val.length
def emptyW : W n := ⟨[], by simp⟩
def emptyIx : Ix n ι := fun _ => emptyW
@[simp] lemma len_emptyW : len (emptyW : W n) = 0 := rfl
@[simp] lemma len_eq_zero (w : W n) : len w = 0 ↔ w = emptyW := by
  cases w; simp [len, emptyW]

variable [Fintype ι]

/-- Total length. -/
def deg (w : Ix n ι) : ℕ := ∑ i, len (w i)

@[simp] lemma deg_emptyIx : deg (emptyIx : Ix n ι) = 0 := by simp [deg, emptyIx]

@[simp] lemma deg_eq_zero (w : Ix n ι) : deg w = 0 ↔ w = emptyIx := by
  simp [deg, emptyIx, funext_iff]

end

section tensorFamily
variable {ι R S : Type*} {μ : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)] [CommRing R]

/-- Tensor a family of units. -/
def tensorFamily : ((i : ι) → GL (μ i) R) →* GL ((i : ι) → μ i) R :=
  (Units.map piKroneckerHom).comp MulEquiv.piUnits.symm.toMonoidHom

variable (p q : (i : ι) → GL (μ i) R)

lemma tensorFamily_val : (tensorFamily p).val = piKronecker (fun i => (p i).val) := rfl

lemma tensorFamily_mul : tensorFamily (fun i => p i * q i) = tensorFamily p * tensorFamily q := map_mul tensorFamily p q

lemma tensorFamily_inv : tensorFamily (fun i => (p i)⁻¹) = (tensorFamily p)⁻¹ := map_inv tensorFamily p

lemma map_tensorFamily [CommRing S] (f : R →+* S) :
    GeneralLinearGroup.map f (tensorFamily p) = tensorFamily (fun i => GeneralLinearGroup.map f (p i)) :=
  Units.ext (piKronecker_map _ _).symm

end tensorFamily

variable {μ R S : Type*}

/-- On the same and lower degrees, prescribed diagonal. -/
def GradedScaling [DecidableEq μ] [CommSemiring R]
    (d : μ → ℕ) (x : R) (M : Matrix μ μ R) : Prop :=
  ∀ i j, d i ≤ d j → M i j = if i = j then x ^ d i else 0

namespace GradedScaling
section
variable [DecidableEq μ] [CommSemiring R]
  {d : μ → ℕ} {x y : R} {M N : Matrix μ μ R}

lemma ge (h : GradedScaling d x M) : ShiftGE (fun i => d i) (fun i => d i) 0 M := by
  intro i j hij
  dsimp at hij
  rw [h i j (by omega), ite_eq_right]
  rintro rfl; omega

lemma diag (h : GradedScaling d x M) (i) : M i i = x ^ d i := by rw [h i i le_rfl, ite_eq_left rfl]

lemma part (h : GradedScaling d x M) :
    shiftPart (fun i => d i) (fun i => d i) 0 M = diagonal (fun i => x ^ d i) := by
  ext i j
  simp only [shiftPart, of_apply, diagonal_apply]
  by_cases e : d i = d j
  · rw [ite_eq_left (by omega), h i j e.le]
  · rw [ite_eq_right (by omega), ite_eq_right (fun hij => e (congrArg _ hij))]

lemma mk (ge : ShiftGE (fun i => d i) (fun i => d i) 0 M)
    (part : shiftPart (fun i => d i) (fun i => d i) 0 M = diagonal (fun i => x ^ d i)) :
    GradedScaling d x M := by
  intro i j hij
  rcases hij.eq_or_lt with e | e
  · simpa [shiftPart, e, diagonal_apply] using congrFun (congrFun part i) j
  · rw [ge (by dsimp; omega), ite_eq_right (fun hij => e.ne (congrArg _ hij))]

protected lemma diagonal : GradedScaling d x (diagonal (fun i => x ^ d i)) := by
  intro i j _
  rw [diagonal_apply]

lemma one : GradedScaling d (1:R) 1 := by simpa using @GradedScaling.diagonal μ R _ _ d 1

lemma mul [Fintype μ] (h : GradedScaling d x M) (h' : GradedScaling d y N) : GradedScaling d (x*y) (M*N) :=
  mk (h.ge.mul h'.ge) <| by
    refine (h.ge.part_mul h'.ge).trans ?_
    rw [h.part, h'.part, diagonal_mul_diagonal]
    simp only [mul_pow]

lemma map [CommSemiring S] (h : GradedScaling d x M) (f : R →+* S) :
    GradedScaling d (f x) (M.map f) := by
  intro i j hij
  rw [map_apply, h i j hij, apply_ite f, map_pow, map_zero]

end

variable [DecidableEq μ] [Fintype μ] {d : μ → ℕ}

lemma inv [CommRing R] {x y : R} {M : GL μ R} (h : GradedScaling d x M.val) (hxy : x*y = 1) :
    GradedScaling d y (M⁻¹).val := by
  refine mk h.ge.inv ?_
  have h1 := h.ge.inv.part_mul h.ge
  rw [Units.inv_mul, zero_add, ShiftHomog.one.part_eq, h.part] at h1
  have h2 := congrArg (· * diagonal (fun i => y ^ d i)) h1
  rw [one_mul, mul_assoc, diagonal_mul_diagonal] at h2
  simpa [← mul_pow, hxy] using h2.symm

omit [Fintype μ] in
lemma iff_triDeg [Field R] {x : R} {M : Matrix μ μ R} :
    GradedScaling d x M ↔ TriDeg (fun i => d i) x M := by
  simp [GradedScaling, TriDeg]

lemma isUnit [Field R] {x : R} {M : Matrix μ μ R}
    (h : GradedScaling d x M) (hx : x ≠ 0) : IsUnit M :=
  (iff_triDeg.mp h).isUnit hx

end GradedScaling

section kron
variable {ι : Type*} {μ : ι → Type*} [Fintype ι] [∀ i, DecidableEq (μ i)]
  [CommSemiring R] {d : ∀ i, μ i → ℕ} {x : R} {M : ∀ i, Matrix (μ i) (μ i) R}

lemma GradedScaling.kron (h : ∀ i, GradedScaling (d i) x (M i)) :
    GradedScaling (fun w => ∑ i, d i (w i)) x (piKronecker M) := by
  intro j k hjk
  rw [piKronecker_apply]
  by_cases he : ∀ i, d i (j i) ≤ d i (k i)
  · simp_rw [fun i => h i _ _ (he i), Fintype.prod_ite_zero, ← funext_iff,
      Finset.prod_pow_eq_pow_sum]
  push Not at he
  obtain ⟨i, hi⟩ := he
  obtain ⟨p, hp⟩ : ∃ p, d p (j p) < d p (k p) := by
    by_contra! ha
    exact hjk.not_gt (Finset.sum_lt_sum (fun p _ => ha p) ⟨i, Finset.mem_univ _, hi⟩)
  rw [ite_eq_right]
  · exact Finset.prod_eq_zero (Finset.mem_univ p) ((h p).ge (by dsimp; omega))
  · rintro rfl; exact hp.false

end kron

/-! ## Slot matrices -/

section
open Function TPower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [DecidableEq μ] [CommSemiring R] (i : ι)

lemma slot_eq (M : Matrix μ μ R) (j k : ι → μ) :
    slot i M j k =
      if (∀ p, p ≠ i → j p = k p) then M (j i) (k i) else 0 := by
  rw [slot_apply']
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.mem_erase, Finset.mem_univ,
    and_true, Finset.prod_const_one, mul_ite, mul_one, mul_zero]

lemma slot_map [CommSemiring S] (M : Matrix μ μ R) (f : R →+* S) :
    (slot i M).map f = slot i (M.map f) := by
  ext; simp [slot_eq, apply_ite f]

variable [Fintype μ]
lemma slot_kron (M : Matrix μ μ R) (A : ι → Matrix μ μ R) :
    slot i M * piKronecker A = piKronecker (update A i (M * A i)) := by
  rw [slot_apply, ← piKronecker_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

lemma kron_slot (M : Matrix μ μ R) (A : ι → Matrix μ μ R) :
    piKronecker A * slot i M = piKronecker (update A i (A i * M)) := by
  rw [slot_apply, ← piKronecker_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

lemma slot_mulVec (M : Matrix μ μ R) (v : (ι → μ) → R) (j : ι → μ) :
    (slot i M *ᵥ v) j = ∑ k, M (j i) k * v (update j i k) := by
  simp only [mulVec, dotProduct, slot_eq, ite_mul, zero_mul, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij' (fun k _ => update j i k) (fun j' _ => j' i)
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun _ h => (update_of_ne h ..).symm
  · simp
  · simp
  · intro j' hj'
    funext p
    by_cases hp : p = i
    · simp [hp]
    rw [update_of_ne hp]
    exact (Finset.mem_filter.mp hj').2 p hp
  · simp

end

/-! ## Right multiplication and switching -/

abbrev Words (R : Type*) (n : ℕ) := TWords R Bool n
abbrev Ones (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  Series.principal R Bool (.fin n)

section
open Series
variable {n : ℕ} [CommRing R]

lemma coeff_test {A B : Matrix μ (W n) R}
    (h : ∀ v : Words R n, A *ᵥ v.coeff = B *ᵥ v.coeff) : A = B :=
  Matrix.ext_of_mulVec_single fun _ => h ⟨_⟩

/-- Right multiplication by a series. -/
def rightMatrix : Words R n →ₗ[R] Matrix (W n) (W n) R :=
  Series.toMatrix.toLinearMap.comp (LinearMap.mul R (Words R n)).flip

variable (f g : Words R n)

lemma rightMatrix_apply (v w : W n) :
    rightMatrix f v w = (Series.W w * f : Words R n) v :=
  toMatrix_apply (LinearMap.mulRight R f) _ _

lemma rightMatrix_mulVec : rightMatrix f *ᵥ g.coeff = (g * f).coeff :=
  toMatrix_mulVec (LinearMap.mulRight R f) _

lemma map_rightMatrix [CommRing S] (φ : R →+* S) :
    (rightMatrix f).map φ = rightMatrix (Series.map φ f) := by
  ext; simp [rightMatrix_apply, ← Series.map_apply]

@[simp] lemma rightMatrix_one : rightMatrix (1 : Words R n) = 1 := by
  apply coeff_test
  simp [rightMatrix_mulVec]

lemma rightMatrix_mul : rightMatrix (f*g) = rightMatrix g * rightMatrix f := by
  apply coeff_test
  simp [← mulVec_mulVec, rightMatrix_mulVec, mul_assoc]

lemma leftMatrix_comm : Commute (leftMatrix f) (rightMatrix g) := by
  apply coeff_test
  simp [← mulVec_mulVec, leftMatrix_mulVec, rightMatrix_mulVec, mul_assoc]

lemma gradedScaling_left (hf : aug f = 1) : GradedScaling len 1 (leftMatrix f) := by
  intro v w hvw
  have h := blockUnitriangular_leftMatrix f hf (i := v) (j := w) (not_lt.mpr hvw)
  simpa [Matrix.one_apply] using h

lemma gradedScaling_right (hf : aug f = 1) : GradedScaling len 1 (rightMatrix f) := by
  intro v w hvw
  rw [rightMatrix_apply,
    ((orderGE_W (R := R) w.val).mono hvw).leading_mul_right]
  simp [hf, BWord.ext_iff, eq_comm]

/-- Transport by a pair of unit-constant words. Pair indexed (source,target). -/
def switch : Ones R n × Ones R n →* GL (W n) R :=
  MonoidHom.toHomUnits {
    toFun a := leftMatrix a.2.val * rightMatrix (a.1⁻¹).val
    map_one' := by simp
    map_mul' := by
      intro a b
      simp only [Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Submonoid.coe_mul, map_mul,
        rightMatrix_mul]
      rw [mul_assoc, mul_assoc, (leftMatrix_comm b.2.val (a.1⁻¹).val).left_comm]
  }

variable (a : Ones R n × Ones R n)
lemma switch_val :
    (switch a).val =
      leftMatrix a.2.val * rightMatrix (a.1⁻¹).val := rfl

lemma switch_mulVec (v : Words R n) :
    (switch a).val *ᵥ v.coeff = (a.2.val * (v * (a.1⁻¹).val)).coeff := by
  rw [switch_val, ← mulVec_mulVec, rightMatrix_mulVec, leftMatrix_mulVec]

lemma gradedScaling_switch : GradedScaling len 1 (switch a).val := by
  simpa only [switch_val, one_mul] using
    (gradedScaling_left _ a.2.property).mul (gradedScaling_right _ (a.1⁻¹).property)

variable [CommRing S] (φ : R →+* S)

def mapOnes : Ones R n →* Ones S n :=
  ((Series.map φ).toMonoidHom.comp (principal _ _ _).subtype).codRestrict _ (by simp)

lemma map_switch :
    GeneralLinearGroup.map φ (switch a) =
      switch ((mapOnes φ) a.1, (mapOnes φ) a.2) := by
  apply Units.ext
  change ((switch a).val.map φ) = _
  rw [switch_val, Matrix.map_mul, map_leftMatrix, map_rightMatrix, switch_val]
  dsimp only
  rw [← map_inv]
  rfl

end

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
