module

public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Common denominator for integral roots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

variable {K R : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R]


def RootDenom (q : R) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a b c : R, b ≠ 0 → a^n = c * b^n → b ∣ q*a

local notation "L" => FractionRing R

private lemma aux (A : Type) [CommRing A] [CharZero A] [IsDomain A] [Algebra A R]
    [Module.Finite A R] [Module.IsTorsionFree A R] [IsIntegrallyClosed A] [IsNoetherianRing A] :
    ∃ q : R, q ≠ 0 ∧ RootDenom q := by
  let f := algebraMap R L
  let := FractionRing.liftAlgebra A L
  have := IsIntegralClosure.finite A (FractionRing A) L (integralClosure A L)
  obtain ⟨m,s,hs⟩ := Module.Finite.exists_fin (R := A) (M := integralClosure A L)
  obtain ⟨q,hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun i => (s i).val)
  simp only [Algebra.smul_def] at hq
  have all (x : integralClosure A L) : ∃ u, f u = f q.val * x.val := by
    have h : x ∈ Submodule.span A (Set.range s) := hs.symm ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem _ hx => obtain ⟨i,rfl⟩ := hx; exact hq i
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨u,h⟩ := ix
      obtain ⟨v,e⟩ := iy
      exact ⟨u+v, by simp [h,e,mul_add]⟩
    | smul a x _ ix =>
      obtain ⟨u,h⟩ := ix
      refine ⟨algebraMap A R a * u, ?_⟩
      rw [map_mul,h]
      change _ = _ * (a • x.val)
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A R L]
      exact mul_left_comm ..
  refine ⟨q.val, nonZeroDivisors.ne_zero q.prop, fun n hn a b c hb he => ?_⟩
  have inj : Function.Injective f := IsFractionRing.injective ..
  have hb' : f b ≠ 0 := by simpa using inj.ne hb
  have hx : IsIntegral A (f a / f b) := by
    apply IsIntegral.of_pow hn
    rw [div_pow, ← map_pow, he, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hb')]
    exact (Algebra.IsIntegral.isIntegral c).algebraMap
  obtain ⟨u,hu⟩ := all ⟨_, (mem_integralClosure_iff ..).mpr hx⟩
  change f u = _ * (f a / f b) at hu
  refine ⟨u, inj ?_⟩
  rw [map_mul, map_mul, hu, ← mul_div_assoc, mul_div_cancel₀ _ hb']

lemma exists_denom (K R : Type) [Field K] [CharZero K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R] :
    ∃ q : R, q ≠ 0 ∧ RootDenom q := by
  obtain ⟨n,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg K R
  let A := MvPolynomial (Fin n) K
  let := g.toRingHom.toAlgebra
  have : Module.Finite A R := hf
  have : Module.IsTorsionFree A R := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  exact aux A
