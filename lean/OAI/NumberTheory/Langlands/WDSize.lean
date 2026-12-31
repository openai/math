module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Sizes at infinity

We need the condition on eigenvalues "algebraic and all conjugates of
norm r", and a way to develop purity theory once for both this condition
and the simpler condition "norm r" (for complex coefficients).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Polynomial

variable {k l : Type*} [Field k] [Field l] [CharZero k] [CharZero l]
  {x y : k} {r s : ℝ}

/-- x is algebraic and every complex conjugate has norm r. -/
def HasAllNorm (x : k) (r : ℝ) : Prop :=
  IsAlgebraic ℚ x ∧ ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → ‖z‖ = r

/-- x is algebraic and every complex conjugate has norm at most r. -/
def AllNormLe (x : k) (r : ℝ) : Prop :=
  IsAlgebraic ℚ x ∧ ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → ‖z‖ ≤ r


section Map

variable {F : Type*} [FunLike F k l] [RingHomClass F k l]

theorem hasAllNorm_map_iff (f : F) : HasAllNorm (f x) r ↔ HasAllNorm x r := by
  let g := (f : k →+* l).toRatAlgHom
  change HasAllNorm (g x) _ ↔ _
  rw [HasAllNorm, HasAllNorm, isAlgebraic_algHom_iff g g.injective, minpoly.algHom_eq g g.injective]

theorem allNormLe_map_iff (f : F) : AllNormLe (f x) r ↔ AllNormLe x r := by
  let g := (f : k →+* l).toRatAlgHom
  change AllNormLe (g x) _ ↔ _
  rw [AllNormLe, AllNormLe, isAlgebraic_algHom_iff g g.injective, minpoly.algHom_eq g g.injective]

theorem HasAllNorm.map (h : HasAllNorm x r) (f : F) : HasAllNorm (f x) r :=
  (hasAllNorm_map_iff f).mpr h

theorem AllNormLe.map (h : AllNormLe x r) (f : F) : AllNormLe (f x) r :=
  (allNormLe_map_iff f).mpr h

end Map

theorem HasAllNorm.norm {x : ℂ} (h : HasAllNorm x r) : ‖x‖ = r :=
  h.2 x (minpoly.aeval _ _)

theorem AllNormLe.norm_le {x : ℂ} (h : AllNormLe x r) : ‖x‖ ≤ r :=
  h.2 x (minpoly.aeval _ _)

theorem HasAllNorm.le (h : HasAllNorm x r) : AllNormLe x r :=
  ⟨h.1, fun z hz => (h.2 z hz).le⟩

theorem AllNormLe.mono (h : AllNormLe x r) (hrs : r ≤ s) :
    AllNormLe x s := ⟨h.1, fun z hz => (h.2 z hz).trans hrs⟩

section

variable [Algebra.IsAlgebraic ℚ k]

private theorem exists_emb {z : ℂ} (hz : aeval z (minpoly ℚ x) = 0) :
    ∃ σ : k →+* ℂ, σ x = z := by
  obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun _ => ⟨(Algebra.IsAlgebraic.isAlgebraic _).isIntegral, IsAlgClosed.splits _⟩) hz
  exact ⟨σ.toRingHom, hσ⟩

theorem hasAllNorm_iff : HasAllNorm x r ↔ ∀ σ : k →+* ℂ, ‖σ x‖ = r := by
  refine ⟨fun h σ => (h.map σ).norm, fun h =>
    ⟨Algebra.IsAlgebraic.isAlgebraic x, fun z hz => ?_⟩⟩
  obtain ⟨σ, rfl⟩ := exists_emb hz
  exact h σ

theorem allNormLe_iff : AllNormLe x r ↔ ∀ σ : k →+* ℂ, ‖σ x‖ ≤ r := by
  refine ⟨fun h σ => (h.map σ).norm_le, fun h =>
    ⟨Algebra.IsAlgebraic.isAlgebraic x, fun z hz => ?_⟩⟩
  obtain ⟨σ, rfl⟩ := exists_emb hz
  exact h σ

end


@[local instance] private theorem closureAlg : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) :=
  algebraicClosure.isAlgebraic _ _

private theorem eq_emb_iff {x : algebraicClosure ℚ k} :
    HasAllNorm (x : k) r ↔ ∀ σ : algebraicClosure ℚ k →+* ℂ, ‖σ x‖ = r :=
  (hasAllNorm_map_iff (algebraicClosure ℚ k).val).trans hasAllNorm_iff

private theorem le_emb_iff {x : algebraicClosure ℚ k} :
    AllNormLe (x : k) r ↔ ∀ σ : algebraicClosure ℚ k →+* ℂ, ‖σ x‖ ≤ r :=
  (allNormLe_map_iff (algebraicClosure ℚ k).val).trans allNormLe_iff

private theorem some_emb : Nonempty (algebraicClosure ℚ k →+* ℂ) :=
  ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩

theorem AllNormLe.nonneg (hx : AllNormLe x r) : 0 ≤ r := by
  lift x to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr hx.1
  obtain ⟨σ⟩ := some_emb (k := k)
  exact (norm_nonneg _).trans (le_emb_iff.mp hx σ)

theorem HasAllNorm.unique (hx : HasAllNorm x r) (hy : HasAllNorm x s) : r = s := by
  lift x to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr hx.1
  obtain ⟨σ⟩ := some_emb (k := k)
  exact (eq_emb_iff.mp hx σ).symm.trans (eq_emb_iff.mp hy σ)

theorem HasAllNorm.mul (hx : HasAllNorm x r) (hy : HasAllNorm y s) :
    HasAllNorm (x * y) (r * s) := by
  lift x to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr hx.1
  lift y to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr hy.1
  refine (eq_emb_iff (x := x * y)).mpr fun σ => ?_
  rw [map_mul, norm_mul, eq_emb_iff.mp hx σ, eq_emb_iff.mp hy σ]

theorem AllNormLe.mul (hx : AllNormLe x r) (hy : AllNormLe y s) :
    AllNormLe (x * y) (r * s) := by
  lift x to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr hx.1
  lift y to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr hy.1
  refine (le_emb_iff (x := x * y)).mpr fun σ => ?_
  rw [map_mul, norm_mul]
  exact mul_le_mul (le_emb_iff.mp hx σ) (le_emb_iff.mp hy σ) (norm_nonneg _) hx.nonneg

theorem AllNormLe.add (hx : AllNormLe x r) (hy : AllNormLe y s) :
    AllNormLe (x + y) (r + s) := by
  lift x to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr hx.1
  lift y to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr hy.1
  refine (le_emb_iff (x := x + y)).mpr fun σ => ?_
  rw [map_add]
  exact (norm_add_le _ _).trans <| add_le_add (le_emb_iff.mp hx σ) (le_emb_iff.mp hy σ)

theorem HasAllNorm.inv (hx : HasAllNorm x r) : HasAllNorm x⁻¹ r⁻¹ := by
  lift x to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr hx.1
  refine (eq_emb_iff (x := x⁻¹)).mpr fun σ => ?_
  rw [map_inv₀, norm_inv, eq_emb_iff.mp hx σ]

theorem hasAllNorm_natCast (n : ℕ) : HasAllNorm (n : k) n :=
  (eq_emb_iff (x := (n : algebraicClosure ℚ k))).mpr fun σ => by simp

theorem hasAllNorm_zero : HasAllNorm (0 : k) 0 := by simpa using hasAllNorm_natCast (k := k) 0

theorem hasAllNorm_one : HasAllNorm (1 : k) 1 := by simpa using hasAllNorm_natCast (k := k) 1

theorem HasAllNorm.pow (hx : HasAllNorm x r) (n : ℕ) : HasAllNorm (x ^ n) (r ^ n) := by
  induction n with
  | zero => simpa using (hasAllNorm_one (k := k))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hx

theorem HasAllNorm.zpow (hx : HasAllNorm x r) (n : ℤ) : HasAllNorm (x ^ n) (r ^ n) := by
  cases n
  · simpa using (hx.pow _)
  · rw [zpow_negSucc, zpow_negSucc]
    exact (hx.pow _).inv

theorem AllNormLe.pow (hx : AllNormLe x r) (n : ℕ) : AllNormLe (x ^ n) (r ^ n) := by
  induction n with
  | zero => simpa using (hasAllNorm_one (k := k)).le
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hx

theorem HasAllNorm.of_pow {n : ℕ} (hn : 0 < n) (hr : 0 ≤ r)
    (h : HasAllNorm (x ^ n) (r ^ n)) : HasAllNorm x r := by
  lift x to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr (h.1.of_pow hn)
  apply eq_emb_iff.mpr
  intro σ
  rw [← pow_left_inj₀ (norm_nonneg _) hr hn.ne', ← norm_pow, ← map_pow]
  exact (eq_emb_iff (x := x ^ n)).mp h σ

theorem AllNormLe.of_pow {n : ℕ} (hn : 0 < n) (hr : 0 ≤ r)
    (h : AllNormLe (x ^ n) (r ^ n)) : AllNormLe x r := by
  lift x to algebraicClosure ℚ k using mem_algebraicClosure_iff.mpr (h.1.of_pow hn)
  apply le_emb_iff.mpr
  intro σ
  apply le_of_pow_le_pow_left₀ hn.ne' hr
  rw [← norm_pow, ← map_pow]
  exact (le_emb_iff (x := x ^ n)).mp h σ

/-- Partial multiplicative norm for developing both variants of purity. -/
structure Scale (k : Type*) [Field k] where
  /-- `hasNorm x r` says that x belongs to the domain and has norm r. -/
  hasNorm : k → ℝ → Prop
  unique {x : k} {r s : ℝ} : hasNorm x r → hasNorm x s → r = s
  natCast (n : ℕ) : hasNorm n n
  mul {x y : k} {r s : ℝ} : hasNorm x r → hasNorm y s → hasNorm (x * y) (r * s)
  inv {x : k} {r : ℝ} : hasNorm x r → hasNorm x⁻¹ r⁻¹
  of_pow {x : k} {r : ℝ} {n : ℕ} : 0 < n → 0 ≤ r → hasNorm (x ^ n) (r ^ n) → hasNorm x r

namespace Scale

/-- Algebraicity and norm at all complex embeddings. -/
def all (k : Type*) [Field k] [CharZero k] : Scale k where
  hasNorm := HasAllNorm
  unique := HasAllNorm.unique
  natCast := hasAllNorm_natCast
  mul := HasAllNorm.mul
  inv := HasAllNorm.inv
  of_pow := HasAllNorm.of_pow

/-- Ordinary complex norm. -/
def complex : Scale ℂ where
  hasNorm x r := ‖x‖ = r
  unique hx hy := hx.symm.trans hy
  natCast n := by simp
  mul hx hy := by rw [norm_mul, hx, hy]
  inv hx := by rw [norm_inv, hx]
  of_pow hn hr h := by
    rw [norm_pow] at h
    exact (pow_left_inj₀ (norm_nonneg _) hr hn.ne').mp h

omit [CharZero k]
variable (p : Scale k)

theorem one : p.hasNorm 1 1 := by simpa using p.natCast 1

theorem pow (hx : p.hasNorm x r) (n : ℕ) : p.hasNorm (x ^ n) (r ^ n) := by
  induction n with
  | zero => simpa using p.one
  | succ n ih => rw [pow_succ, pow_succ]; exact p.mul ih hx

theorem zpow (hx : p.hasNorm x r) (n : ℤ) : p.hasNorm (x ^ n) (r ^ n) := by
  cases n
  · simpa using (p.pow hx _)
  · rw [zpow_negSucc, zpow_negSucc]; exact p.inv (p.pow hx _)

end Scale

end OAI.NumberTheory.Langlands
