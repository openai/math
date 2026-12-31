module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Differences
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Translation and integrality

If f (continuous with finite translates) is integral over B, then f ∈ B.
In particular its translation representation is semisimple.

Use the composition series of the translation representation. We need to show any map F
from a simple continuous representation V to integral functions modulo B is zero.
Untwist: w(g) = F(ρ(g⁻¹)x)(g), for each x ∈ V. Written using a basis, this is still integral,
and its differences are in B by equivariance modulo B. So w ∈ B by the difference lemma.
Retwist and conclude.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse

open FRep Module

variable {K G : Type} [Field K] [Group G]
  [TopologicalSpace K] [TopologicalSpace G]
  [IsTopologicalRing K] [CharZero K]

local notation "B" => heart K G


private theorem diag {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : V →ₗ[K] (G → K)) (x : G → V) (D : Subalgebra K (G → K)) (hD : B ≤ D)
    (hF : ∀ y, F y ∈ D) (hx : ∀ l : Dual K V, (fun g => l (x g)) ∈ B) :
    (fun g => F (x g) g) ∈ D := by
  let b := finBasis K V
  have e : (fun g => F (x g) g) = ∑ i, (fun g => b.coord i (x g)) * F (b i) := by
    funext g
    conv => lhs; rw [← b.sum_repr (x g)]
    simp only [map_sum, map_smul, Finset.sum_apply]
    rfl
  rw [e]
  exact D.sum_mem fun i _ => D.mul_mem (hD (hx _)) (hF _)

variable [IsTopologicalGroup G]

private theorem simple {U : FRep K G} (c : U.IsContinuous) (s : U.Semisimple)
    (F : U →ₗ[K] (G → K)) (hi : ∀ x, IsIntegral B (F x))
    (he : ∀ g x, rightTranslate g (F x) - F (U.ρ g x) ∈ B)
    (y : U) : F y ∈ B := by
  let π g : (G → K) →ₗ[K] K := LinearMap.proj g
  let w : U →ₗ[K] (G → K) := LinearMap.pi fun g => π g ∘ₗ F ∘ₗ U.ρ (g⁻¹)
  have hw (x) : w x ∈ B := by
    apply differences
    · intro h
      let H := rightTranslate h ∘ₗ F ∘ₗ U.ρ (h⁻¹) - F
      have hH (z) : H z ∈ B := by
        have a := he h (U.ρ (h⁻¹) z)
        rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at a
        exact a
      have e : rightTranslate h (w x) - w x = fun g => H (U.ρ (g⁻¹) x) g := by
        funext g
        change F (U.ρ ((g * h)⁻¹) x) (g * h) - _ = _
        rw [mul_inv_rev, map_mul]
        rfl
      rw [e]
      exact diag _ _ _ le_rfl hH (heart_inv_coeff c s x)
    · rw [← mem_integralClosure_iff]
      let D := (integralClosure B (G → K)).restrictScalars K
      have hD : B ≤ D := fun f hf => (integralClosure B (G → K)).algebraMap_mem ⟨f, hf⟩
      exact diag F (fun g => U.ρ (g⁻¹) x) D hD
        (fun z => (mem_integralClosure_iff ..).mpr (hi z)) (heart_inv_coeff c s x)
  have e : F y = fun g => w (U.ρ g y) g := by
    funext g
    change F y g = F (U.ρ (g⁻¹) (U.ρ g y)) g
    rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply]
  rw [e]
  exact diag _ _ _ le_rfl hw (heart_coeff c s y)

private theorem devissage {U : FRep K G} (c : U.IsContinuous)
    (F : U →ₗ[K] (G → K)) (hi : ∀ x, IsIntegral B (F x))
    (he : ∀ g x, rightTranslate g (F x) - F (U.ρ g x) ∈ B)
    (y : U) : F y ∈ B := by
  induction U using ses_induction with
  | zero U h =>
    have := U.dim_eq_zero_iff.mp h
    rw [Subsingleton.elim y 0, map_zero]
    exact (B).zero_mem
  | step X U Z e s ih =>
    obtain ⟨i, p, ex⟩ := e
    have sub (x x') (h : p x = p x') : F x - F x' ∈ B := by
      rw [← map_sub]
      obtain ⟨z, hz⟩ := (ex.exact (x - x')).mp (by rw [map_sub, h, sub_self])
      rw [← hz]
      refine simple (c.of_injective i ex.injective) s.semisimple
        (F ∘ₗ i.toLinearMap) (fun _ => hi _) (fun g z => ?_) z
      change _ - F (i _) ∈ B
      rw [i.comm]
      exact he g _
    obtain ⟨t, ht⟩ := projective_lifting_property p.toLinearMap LinearMap.id ex.surjective
    have rt (z) : p (t z) = z := DFunLike.congr_fun ht z
    rw [← sub_add_cancel (F y) (F (t (p y)))]
    apply (B).add_mem (sub _ _ (rt _).symm)
    refine ih (c.of_surjective p ex.surjective) (F ∘ₗ t) (fun _ => hi _) (fun g z => ?_) (p y)
    rw [← sub_add_sub_cancel _ (F (U.ρ g (t z)))]
    exact (B).add_mem (he g _) (sub _ _ (by rw [p.comm, rt, rt]))

/-- Semisimplicity criterion by integrality. -/
theorem semisimple_of_integral {f : G → K} (h : FiniteTranslates f)
    (c : Continuous f) (hi : IsIntegral B f) :
    (translateRep h).Semisimple := by
  apply heart_semisimple
  refine devissage (h.isContinuous_iff.mpr c) (translateSpan f).subtype ?_ ?_ h.vec
  · let D := (integralClosure B (G → K)).restrictScalars K
    have hD : translateSpan f ≤ D.toSubmodule :=
      translateSpan_le.mpr fun g => (mem_integralClosure_iff ..).mpr (integral_shift hi g)
    exact fun x => (mem_integralClosure_iff ..).mp (hD x.property)
  · intro g x
    change rightTranslate g x.val - rightTranslate g x.val ∈ B
    rw [sub_self]
    exact (B).zero_mem

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
