module

public import OAI.NumberTheory.ShaAV.Taylor.Core
public import OAI.NumberTheory.ShaAV.Taylor.Index

/-!
# Coefficients in weighted Taylor rings

`Taylor.coeff d` extracts a coefficient; `Taylor.equiv` says these identify
the module with a product of copies of the coefficient ring indexed by
`Taylor.idx`. Also constants, variables and monomials.

The API and naming here and in `Taylor.Basic` intentionally follow the
mathlib `MvPowerSeries` API (in particular `Mathlib.RingTheory.MvPowerSeries.Basic`
by Johan Commelin and Kenny Lau, Copyright (c) 2019 Johan Commelin,
Apache 2.0) where applicable; i.e. some lemma names and statements
are adapted for these new rings.
-/

public section
noncomputable section
namespace SAV.Taylor

open Function

variable {σ : Type*} {w : σ → ℕ} {n : ℕ} {R : Type*} [CommRing R]

section Coeff

private def coeffAux (d : σ →₀ ℕ) (x : Taylor w n R) : R :=
  if d.weight w ≤ n then MvPowerSeries.coeff d (cut_surjective w n x).choose else 0

private theorem coeffAux_cut (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeffAux d (cut w n f) = if d.weight w ≤ n then f.coeff d else 0 := by
  unfold coeffAux
  split
  · exact (cut_eq_cut_iff w n ..).mp (cut_surjective w n _).choose_spec d ‹_›
  · rfl

/-- Coefficient, extended by zero outside the packet. -/
def coeff (d : σ →₀ ℕ) : Taylor w n R →ₗ[R] R where
  toFun := coeffAux d
  map_add' x y := by
    induction x using induction_on
    induction y using induction_on
    rw [← map_add, coeffAux_cut, coeffAux_cut, coeffAux_cut]
    split
    · rw [map_add]
    · rw [add_zero]
  map_smul' c x := by
    induction x using induction_on
    rw [← map_smul, coeffAux_cut, coeffAux_cut, RingHom.id_apply]
    split
    · rw [map_smul]
    · rw [smul_zero]

variable {d : σ →₀ ℕ}

theorem coeff_cut_eq_ite (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (cut w n f) = if d.weight w ≤ n then f.coeff d else 0 :=
  coeffAux_cut d f

@[simp]
theorem coeff_cut (hd : d.weight w ≤ n) (f : MvPowerSeries σ R) :
    coeff d (cut w n f) = f.coeff d := by
  rw [coeff_cut_eq_ite, if_pos hd]

theorem coeff_eq_zero (hd : n < d.weight w) (x : Taylor w n R) : x.coeff d = 0 := by
  induction x using induction_on
  rw [coeff_cut_eq_ite, if_neg (not_le.mpr hd)]

@[ext]
theorem ext {x y : Taylor w n R} (h : ∀ d : σ →₀ ℕ, d.weight w ≤ n → x.coeff d = y.coeff d) :
    x = y := by
  induction x using induction_on
  induction y using induction_on
  rw [cut_eq_cut_iff]
  exact fun d hd ↦ (coeff_cut hd _).symm.trans ((h d hd).trans (coeff_cut hd _))

theorem coeff_mul [DecidableEq σ] (hd : d.weight w ≤ n) (x y : Taylor w n R) :
    coeff d (x * y) =
      ∑ p ∈ Finset.antidiagonal d, x.coeff p.1 * y.coeff p.2 := by
  induction x using induction_on
  induction y using induction_on
  rw [← map_mul, coeff_cut hd, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp, map_add] at hd
  rw [coeff_cut (le_trans (Nat.le_add_right ..) hd), coeff_cut (le_trans (Nat.le_add_left ..) hd)]

theorem coeff_smul {A : Type*} [CommSemiring A] [Algebra A R] (d : σ →₀ ℕ)
    (a : A) (x : Taylor w n R) :
    coeff d (a • x) = a • x.coeff d :=
  (coeff d).map_smul_of_tower a x

end Coeff

section Equiv

/-- Zero-extended series. -/
def toSeries : Taylor w n R →ₗ[R] MvPowerSeries σ R where
  toFun x d := x.coeff d
  map_add' x y := MvPowerSeries.ext fun _ ↦ map_add (coeff _) x y
  map_smul' r x := MvPowerSeries.ext fun _ ↦ map_smul (coeff _) r x

@[simp]
theorem coeff_toSeries (d : σ →₀ ℕ) (x : Taylor w n R) :
    MvPowerSeries.coeff d x.toSeries = x.coeff d := by
  exact Eq.refl _

@[simp]
theorem cut_toSeries (x : Taylor w n R) : cut w n x.toSeries = x := by
  ext d hd; rw [coeff_cut hd, coeff_toSeries]

theorem toSeries_injective : Injective (toSeries (w := w) (n := n) (R := R)) :=
  LeftInverse.injective cut_toSeries

variable (w n R)

/-- Coefficients identify the Taylor module with a product. -/
def equiv : Taylor w n R ≃ₗ[R] (idx w n → R) :=
  LinearEquiv.ofBijective (LinearMap.pi (fun d : idx w n ↦ coeff d)) (by
    constructor
    · exact fun _ _ h ↦ ext fun d hd ↦ congrFun h ⟨d, hd⟩
    · intro v
      let f : MvPowerSeries σ R := fun d ↦ if h : d.weight w ≤ n then v ⟨d, h⟩ else 0
      refine ⟨cut w n f, funext fun d ↦ ?_⟩
      change coeff d (cut w n f) = v d
      rw [coeff_cut d.property]
      exact dif_pos d.property)

variable {w n R}

@[simp]
theorem equiv_apply (x : Taylor w n R) (d : idx w n) :
    equiv w n R x d = coeff d x := by
  exact Eq.refl _

theorem coeff_equiv_symm_apply {d : σ →₀ ℕ} (hd : d.weight w ≤ n) (v : idx w n → R) :
    coeff d ((equiv w n R).symm v) = v ⟨d, hd⟩ := by
  simpa only [equiv_apply] using congrFun ((equiv w n R).apply_symm_apply v) ⟨d, hd⟩

end Equiv

section ConstantCoeff

theorem coeff_zero_C (r : R) : coeff 0 (C r : Taylor w n R) = r := by
  rw [← cut_C, coeff_cut (by simp), MvPowerSeries.coeff_zero_C]

theorem coeff_C [DecidableEq σ] (d : σ →₀ ℕ) (r : R) :
    coeff d (C r : Taylor w n R) = if d = 0 then r else 0 := by
  split
  next h => rw [h, coeff_zero_C]
  next h => rw [← cut_C, coeff_cut_eq_ite, MvPowerSeries.coeff_C, if_neg h, ite_self]

theorem coeff_one [DecidableEq σ] (d : σ →₀ ℕ) :
    coeff d (1 : Taylor w n R) = if d = 0 then 1 else 0 := by
  rw [← map_one (C (R := R)), coeff_C]

theorem coeff_C_mul (d : σ →₀ ℕ) (r : R) (x : Taylor w n R) :
    coeff d (C r * x) = r * x.coeff d := by
  rw [C_eq_algebraMap, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem coeff_mul_C (d : σ →₀ ℕ) (x : Taylor w n R) (r : R) :
    coeff d (x * C r) = x.coeff d * r := by
  rw [mul_comm, coeff_C_mul, mul_comm]

/-- Augmentation. -/
def constantCoeff : Taylor w n R →ₐ[R] R where
  toFun x := x.coeff 0
  map_one' := by classical simp [coeff_one]
  map_mul' x y := by classical simp [coeff_mul (by simp : (0 : σ →₀ ℕ).weight w ≤ n)]
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' := coeff_zero_C

@[simp]
theorem coeff_zero_eq_constantCoeff (x : Taylor w n R) :
    x.coeff 0 = x.constantCoeff := by exact Eq.refl _

@[simp]
theorem constantCoeff_cut (f : MvPowerSeries σ R) :
    constantCoeff (cut w n f) = f.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff, coeff_cut (by simp),
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem constantCoeff_toSeries (x : Taylor w n R) :
    MvPowerSeries.constantCoeff x.toSeries = x.constantCoeff := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toSeries,
    coeff_zero_eq_constantCoeff]

@[simp]
theorem constantCoeff_C (r : R) : constantCoeff (C r : Taylor w n R) = r :=
  coeff_zero_C r

theorem C_injective : Injective (C (w := w) (n := n) (R := R)) :=
  LeftInverse.injective constantCoeff_C

theorem constantCoeff_surjective : Surjective (constantCoeff (w := w) (n := n) (R := R)) :=
  RightInverse.surjective constantCoeff_C

instance [Nontrivial R] : Nontrivial (Taylor w n R) :=
  C_injective.nontrivial

end ConstantCoeff

section Monomial

/-- A monomial (zero above the weight cutoff). -/
def monomial (d : σ →₀ ℕ) : R →ₗ[R] Taylor w n R :=
  (cut w n).toLinearMap.comp (MvPowerSeries.monomial d)

@[simp]
theorem cut_monomial (d : σ →₀ ℕ) (r : R) :
    cut w n (MvPowerSeries.monomial d r) = monomial d r := by exact Eq.refl _

@[simp]
theorem monomial_zero (r : R) : monomial 0 r = (C r : Taylor w n R) := by
  rw [← cut_monomial, MvPowerSeries.monomial_zero_eq_C_apply, cut_C]

theorem monomial_mul_monomial (d e : σ →₀ ℕ) (r s : R) :
    monomial d r * monomial e s = (monomial (d + e) (r * s) : Taylor w n R) := by
  rw [← cut_monomial, ← cut_monomial, ← map_mul, MvPowerSeries.monomial_mul_monomial, cut_monomial]

theorem coeff_monomial [DecidableEq σ] {d : σ →₀ ℕ} (hd : d.weight w ≤ n)
    (e : σ →₀ ℕ) (r : R) :
    coeff d (monomial e r : Taylor w n R) = if d = e then r else 0 := by
  rw [← cut_monomial, coeff_cut hd, MvPowerSeries.coeff_monomial]

theorem monomial_eq_zero {d : σ →₀ ℕ} (hd : n < d.weight w) (r : R) :
    (monomial d r : Taylor w n R) = 0 := by
  classical
  ext e he
  rw [coeff_monomial he, map_zero, if_neg]
  intro h
  exact hd.not_ge (h ▸ he)

theorem sum_monomial_eq [Fintype (idx w n)] (x : Taylor w n R) :
    ∑ a : idx w n, monomial a (x.coeff a) = x := by
  classical
  ext d hd
  rw [map_sum, Finset.sum_eq_single (⟨d, hd⟩ : idx w n)]
  · rw [coeff_monomial hd, if_pos rfl]
  · intro b _ hb
    rw [coeff_monomial hd, if_neg (fun h ↦ hb (idx.ext h.symm))]
  · simp

/-- Variable (zero if its weight exceeds `n`). -/
def X (i : σ) : Taylor w n R := cut w n (MvPowerSeries.X i)

@[simp]
theorem cut_X (i : σ) : cut w n (MvPowerSeries.X i) = (X i : Taylor w n R) := by
  exact Eq.refl _

theorem X_eq (i : σ) : (X i : Taylor w n R) = monomial (Finsupp.single i 1) 1 := by
  rw [← cut_X, MvPowerSeries.X_def, cut_monomial]

theorem X_pow_eq (i : σ) (m : ℕ) :
    (X i : Taylor w n R) ^ m = monomial (Finsupp.single i m) 1 := by
  rw [← cut_X, ← map_pow, MvPowerSeries.X_pow_eq, cut_monomial]

theorem coeff_X [DecidableEq σ] {d : σ →₀ ℕ} (hd : d.weight w ≤ n) (i : σ) :
    coeff d (X i : Taylor w n R) = if d = Finsupp.single i 1 then 1 else 0 := by
  rw [X_eq, coeff_monomial hd]

@[simp]
theorem constantCoeff_X (i : σ) : constantCoeff (X i : Taylor w n R) = 0 := by
  rw [← cut_X, constantCoeff_cut, MvPowerSeries.constantCoeff_X]

theorem monomial_eq (d : σ →₀ ℕ) (r : R) :
    (monomial d r : Taylor w n R) = C r * d.prod fun i m ↦ X i ^ m := by
  rw [← cut_monomial, MvPowerSeries.monomial_eq', map_mul, cut_C, map_finsuppProd]
  simp only [map_pow, cut_X]

end Monomial

end SAV.Taylor
