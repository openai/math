module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import OAI.NumberTheory.ShaAV.PV.Coord
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Restrictions of formal series to lines
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.NN

open MvPowerSeries

variable {σ K : Type*} [Finite σ] [CommRing K]

omit [Finite σ] in
theorem res_zero (a : σ → K) (i : σ) :
    constantCoeff (a i • (PowerSeries.X : PowerSeries K)) = 0 := by
  change PowerSeries.constantCoeff _ = _
  simp

/-- Restrict a series to a line through the origin. -/
def line (a : σ → K) : MvPowerSeries σ K →ₐ[K] PowerSeries K :=
  substAlgHom (hasSubst_of_constantCoeff_zero (res_zero a))

theorem line_X (a : σ → K) (i : σ) :
    line a (X i) = a i • PowerSeries.X :=
  substAlgHom_X _ _

theorem line_homogeneous (a : σ → K) {n : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsHomogeneous n) :
    line a P = (P.eval a) • (PowerSeries.X ^ n) := by
  rw [line, substAlgHom_coe, Algebra.smul_def, MvPolynomial.map_eval]
  let φ := algebraMap K (PowerSeries K)
  change MvPolynomial.eval₂ φ _ P = _
  have : (fun i => a i • (PowerSeries.X : PowerSeries K)) =
      (PowerSeries.X : PowerSeries K) • (φ ∘ a) := by
    funext i
    rw [Algebra.smul_def]
    exact mul_comm _ _
  rw [this, MvPolynomial.eval₂_eq_eval_map, (hP.map φ).eval_smul]
  exact mul_comm _ _

/-- Homogeneous part of a series, as a polynomial. -/
def part (n : ℕ) (f : MvPowerSeries σ K) : MvPolynomial σ K :=
  MvPolynomial.homogeneousComponent n (truncTotal (n + 1) f)

theorem homogeneous_part (n : ℕ) (f : MvPowerSeries σ K) :
    (part n f).IsHomogeneous n :=
  MvPolynomial.homogeneousComponent_isHomogeneous _ _

theorem coeff_part (n : ℕ) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) :
    (part n f).coeff α = if α.degree = n then coeff α f else 0 := by
  rw [part, MvPolynomial.coeff_homogeneousComponent, coeff_truncTotal_eq_ite]
  split
  · subst n
    rw [if_pos (Nat.lt_succ_self _)]
  · rfl

theorem coe_part (n : ℕ) (f : MvPowerSeries σ K) :
    (part n f : MvPowerSeries σ K) = homogeneousComponent n f := by
  ext α
  rw [coeff_homogeneousComponent, ← coeff_part]
  rfl

theorem coeff_line (a : σ → K) (n : ℕ) (f : MvPowerSeries σ K) :
    PowerSeries.coeff n (line a f) = (part n f).eval a := by
  have h : truncTotal (n + 1) (line a f) =
      truncTotal (n + 1) (∑ i ∈ Finset.range (n + 1), line a (part i f)) := by
    simp only [coe_part, line, substAlgHom_apply]
    exact truncTotal_subst_eq_truncTotal_sum_subst
      (hasSubst_of_constantCoeff_zero (res_zero a)) (res_zero a)
  have h' := congrArg (fun p => AddMonoidAlgebra.coeff p (Finsupp.single () n)) h
  simp only [coeff_truncTotal_eq_ite, Finsupp.degree_single, if_pos (Nat.lt_succ_self n),
    PowerSeries.coeff_coeToMvPowerSeries] at h'
  rw [h']
  simp [line_homogeneous _ (homogeneous_part _ _), PowerSeries.coeff_X_pow]

open Classical in
def axisDir (z : σ) (i : σ) : K := if i = z then 1 else 0

omit [Finite σ] in
theorem eval_axisDir (z : σ) {n : ℕ} {P : MvPolynomial σ K} (hP : P.IsHomogeneous n) :
    P.eval (axisDir z) = P.coeff (Finsupp.single z n) := by
  classical
  rw [MvPolynomial.eval_eq, Finset.sum_eq_single (Finsupp.single z n)]
  · rw [Finset.prod_eq_one, mul_one]
    intro i hi
    have : i = z := by
      by_contra h
      simp [Finsupp.single_eq_of_ne h] at hi
    simp [this, axisDir]
  · intro α hα hne
    obtain ⟨i, hi, hne'⟩ : ∃ i ∈ α.support, i ≠ z := by
      by_contra! h
      have hdeg : α.degree = n := by
        rw [Finsupp.degree_eq_weight_one]
        exact hP (MvPolynomial.mem_support_iff.mp hα)
      have heq : α = Finsupp.single z (α z) := by
        ext i
        by_cases hi : i = z
        · simp [hi]
        · rw [Finsupp.single_eq_of_ne hi]
          exact not_not.mp fun hn => hi (h i (Finsupp.mem_support_iff.mpr hn))
      rw [heq, Finsupp.degree_single] at hdeg
      exact hne (hdeg ▸ heq)
    rw [Finset.prod_eq_zero hi, mul_zero]
    rw [axisDir, if_neg hne', zero_pow (Finsupp.mem_support_iff.mp hi)]
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

/-- Restrict to a coordinate axis. -/
def axis (z : σ) : MvPowerSeries σ K →ₐ[K] PowerSeries K :=
  line (axisDir z)

theorem coeff_axis (z : σ) (n : ℕ) (f : MvPowerSeries σ K) :
    PowerSeries.coeff n (axis z f) = coeff (Finsupp.single z n) f := by
  rw [axis, coeff_line, eval_axisDir z (homogeneous_part n f), coeff_part,
    Finsupp.degree_single, if_pos rfl]

end SAV.NN
