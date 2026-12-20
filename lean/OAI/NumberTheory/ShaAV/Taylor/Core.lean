module

public import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Weighted Taylor rings

For any weight function `w : σ → ℕ`, bound `n : ℕ` (**inclusive**) and
commutative ring `R`, `Taylor w n R` is the algebra of power series truncated
to weight at most `n`. In our applications `σ` is finite and weights are
positive, so only finitely many coefficients survive. The truncation map
is `Taylor.cut w n` (a surjective algebra homomorphism).

This file constructs the ring; most of the API lives in `Taylor.Basic`.
-/

universe u v

noncomputable section

namespace SAV

variable {σ : Type u} (w : σ → ℕ) (n : ℕ) (R : Type v) [CommRing R]

namespace Taylor

-- Implementation: any ring with a surjection satisfying this kernel
-- condition. Downstream defeq doesn't need to see the quotient construction.
private structure Core where
  T : Type (max u v)
  [ring : CommRing T]
  mkHom : MvPowerSeries σ R →+* T
  surj : Function.Surjective mkHom
  ker : ∀ f, mkHom f = 0 ↔ ∀ d : σ →₀ ℕ, d.weight w ≤ n → f.coeff d = 0

private def ideal : Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ d : σ →₀ ℕ, d.weight w ≤ n → f.coeff d = 0}
  zero_mem' := fun d _ ↦ map_zero _
  add_mem' hf hg d h := by rw [map_add, hf d h, hg d h, add_zero]
  smul_mem' f _ hg d h := by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    have hab' : a + b = d := Finset.mem_antidiagonal.mp hab
    have hb : b.weight w ≤ n :=
      le_trans (by rw [← hab', map_add]; exact Nat.le_add_left ..) h
    exact mul_eq_zero_of_right _ (hg _ hb)

private theorem core_nonempty : Nonempty (Core w n R) :=
  ⟨{ T := MvPowerSeries σ R ⧸ ideal w n R
     mkHom := Ideal.Quotient.mk _
     surj := Ideal.Quotient.mk_surjective
     ker := fun _ ↦ Ideal.Quotient.eq_zero_iff_mem }⟩

private def core : Core w n R := Classical.choice (core_nonempty w n R)

end Taylor

public section

/-- Power series truncated to weight at most `n`. -/
def Taylor : Type (max u v) := (Taylor.core w n R).T

namespace Taylor

variable {w n R}

namespace Impl

@[implicit_reducible]
def rawRing : CommRing (Taylor w n R) := (core w n R).ring

attribute [local instance] rawRing

private def rawCut : MvPowerSeries σ R →+* Taylor w n R := (core w n R).mkHom

def rawC : R →+* Taylor w n R := rawCut.comp MvPowerSeries.C

-- Fix ℕ/ℤ algebra diamonds: align casts and scalar actions definitionally.
abbrev patch {A : Type*} [CommRing A] (f : R →+* A) : CommRing A where
  __ := (inferInstance : CommRing A)
  nsmul m x := f m * x
  zsmul m x := f m * x
  natCast m := f m
  intCast m := f m
  nsmul_zero x := show f (↑(0 : ℕ)) * x = 0 by simp
  nsmul_succ m x := show f ↑(m + 1) * x = f ↑m * x + x by simp [add_mul]
  zsmul_zero' x := show f (↑(0 : ℤ)) * x = 0 by simp
  zsmul_succ' m x := show f (↑(m.succ : ℤ)) * x = f (↑(m : ℤ)) * x + x by simp [add_mul]
  zsmul_neg' m x := show f (↑(Int.negSucc m)) * x = -(f (↑(m.succ : ℤ)) * x) by simp [add_mul]
  natCast_zero := show f (↑(0 : ℕ)) = 0 by simp
  natCast_succ m := show f ↑(m + 1) = f ↑m + 1 by simp
  intCast_ofNat m := show f (↑(m : ℤ)) = f ↑m by simp
  intCast_negSucc m := show f (↑(Int.negSucc m)) = -f ↑(m + 1) by simp

end Impl

instance : CommRing (Taylor w n R) :=
  letI : CommRing (Taylor w n R) := Impl.rawRing
  Impl.patch (Impl.rawC (R := R))

/-- Constants. -/
@[implicit_reducible, expose]
def C : R →+* Taylor w n R := { Impl.rawC with }

variable {A B : Type*} [CommSemiring A] [CommSemiring B]

instance [Algebra A R] : Algebra A (Taylor w n R) :=
  (C.comp (algebraMap A R)).toAlgebra

theorem C_eq_algebraMap : C = algebraMap R (Taylor w n R) := rfl

theorem algebraMap_apply [Algebra A R] (a : A) :
    algebraMap A (Taylor w n R) a = C (algebraMap A R a) := rfl

instance [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R] :
    IsScalarTower A B (Taylor w n R) :=
  .of_algebraMap_eq fun a ↦ congrArg C (IsScalarTower.algebraMap_apply A B R a)

variable (w n)

/-- Truncate a series to the weighted Taylor ring. -/
def cut : MvPowerSeries σ R →ₐ[R] Taylor w n R where
  toRingHom := { Impl.rawCut with }
  commutes' _ := rfl

theorem cut_surjective : Function.Surjective (cut (R := R) w n) :=
  (core w n R).surj

theorem cut_eq_zero_iff (f : MvPowerSeries σ R) :
    cut w n f = 0 ↔ ∀ d : σ →₀ ℕ, d.weight w ≤ n → f.coeff d = 0 :=
  (core w n R).ker f

theorem cut_eq_cut_iff (f g : MvPowerSeries σ R) :
    cut w n f = cut w n g ↔ ∀ d : σ →₀ ℕ, d.weight w ≤ n → f.coeff d = g.coeff d := by
  rw [← sub_eq_zero, ← map_sub, cut_eq_zero_iff]
  simp only [map_sub, sub_eq_zero]

@[simp]
theorem cut_C (r : R) : cut w n (MvPowerSeries.C r) = C r :=
  (cut w n).commutes r

variable {w n}

/-- To prove something about a Taylor element, assume it is `cut w n f`. -/
@[elab_as_elim]
theorem induction_on {motive : Taylor w n R → Prop} (x : Taylor w n R)
    (cut : ∀ f, motive (cut w n f)) : motive x := by
  obtain ⟨f, rfl⟩ := cut_surjective w n x
  exact cut f

end Taylor

end

end SAV
