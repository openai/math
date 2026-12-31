module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Smooth.Field

/-!
# Formal differentiation over the rationals

Detecting algebraicity and extending real derivations to ℂ.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM
variable {L : Type} [Field L] [CharZero L]

private lemma smooth_field (K : Type) [Field K] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  have := CharZero.of_module (R := K) (M := L)
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

private lemma smooth_domain (R : Type) [CommRing R] [IsDomain R] [Algebra R L]
    (h : Function.Injective (algebraMap R L)) : Algebra.FormallySmooth R L := by
  let K := FractionRing R
  let := (IsFractionRing.lift (K := K) h).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap h x).symm
  have : Algebra.FormallySmooth R K := .of_isLocalization (nonZeroDivisors R)
  have := smooth_field (L := L) K
  exact .comp R K L

open TrivSqZeroExt Polynomial

private lemma shift {x : L} (h : Transcendental ℚ x) :
    ∃ f : L →+* TrivSqZeroExt L L, (∀ y, (f y).fst = y) ∧ (f x).snd = 1 := by
  let e : TrivSqZeroExt L L := inl x + inr 1
  let := (aeval (R := ℚ) x).toRingHom.toAlgebra
  let := (aeval (R := ℚ) e).toRingHom.toAlgebra
  have : Algebra.FormallySmooth ℚ[X] L := smooth_domain _ (transcendental_iff_injective.mp h)
  let g : TrivSqZeroExt L L →ₐ[ℚ[X]] L :=
    { (fstHom ℚ L L).toRingHom with
      commutes' := fun y => by
        change fstHom ℚ L L (aeval e y) = aeval x y
        rw [← aeval_algHom_apply]
        have : fstHom ℚ L L e = x := by change fst e = x; simp [e]
        rw [this] }
  have hs : Function.Surjective g := fun y => ⟨inl y,rfl⟩
  have hn : IsNilpotent (RingHom.ker g) := by
    refine ⟨2, ?_⟩
    rw [pow_two (RingHom.ker g)]
    apply le_bot_iff.mp
    apply Ideal.mul_le.mpr
    change ∀ u, fst u = 0 → ∀ v, fst v = 0 → u*v = 0
    intro u hu v hv
    ext <;> simp [hu,hv]
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id _ _) g hs hn
  refine ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ _) g hs hn, ?_⟩
  have hf : f (aeval x X) = aeval e X := f.commutes X
  simp only [aeval_X] at hf
  change (f x).snd = 1
  simp [hf,e]

theorem alg_of_deriv {x : L} (h : ∀ δ : Derivation ℚ L L, δ x = 0) :
    IsAlgebraic ℚ x := by
  by_contra hx
  obtain ⟨f,hf,hx'⟩ := shift hx
  let f' : L →ₗ[ℚ] TrivSqZeroExt L L := { f with map_smul' := map_rat_smul f }
  let δ : Derivation ℚ L L := {
    toLinearMap := ((sndHom L L).restrictScalars ℚ).comp f'
    map_one_eq_zero' := by change snd (f 1) = 0; simp
    leibniz' := fun a b => by
      change snd (f _) = a * snd (f b) + b * snd (f a)
      simp [hf, mul_comm] }
  exact one_ne_zero (hx'.symm.trans (h δ))

abbrev Diff := Derivation ℚ ℝ ℝ

namespace Diff

variable (d : Diff)

def addC : ℂ →+ ℂ where
  toFun z := ⟨d z.re, d z.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' _ _ := by apply Complex.ext <;> simp

/-- Extension commuting with complex conjugation. -/
def extC : Derivation ℚ ℂ ℂ where
  toLinearMap := { addC d with map_smul' := map_rat_smul (addC d) }
  map_one_eq_zero' := by
    change Complex.mk _ _ = 0
    apply Complex.ext <;> simp
  leibniz' z w := by
    change Complex.mk _ _ = z * Complex.mk _ _ + w * Complex.mk _ _
    apply Complex.ext <;> simp [Derivation.leibniz] <;> ring

@[simp]
theorem extC_re (z : ℂ) : (extC d z).re = d z.re := rfl

@[simp]
theorem extC_im (z : ℂ) : (extC d z).im = d z.im := rfl

theorem extC_star (z : ℂ) : extC d (star z) = star (extC d z) := by
  apply Complex.ext <;> simp

end Diff
end OAI.NumberTheory.Langlands.GM
