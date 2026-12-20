module

public import OAI.NumberTheory.RankCircuits.Over
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import OAI.LinearAlgebra.TensorProduct.Induction

public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Over

open NumberField Module

variable {K R ι : Type*} [Field K] [NumberField K] [CommRing R]



variable {S : Type*} [CommRing S] [IsGalois ℚ K]

def atColor (f : R →+* S) (v : K →+* S) (σ : Gal(K/ℚ)) : Over K R →+* S :=
  lift f ((v.comp σ.toAlgHom.toRingHom).comp (algebraMap (𝓞 K) K))

omit [IsGalois ℚ K] in
@[simp] lemma atColor_tmul (f : R →+* S) (v : K →+* S) (σ : Gal(K/ℚ)) (x y) :
    atColor f v σ (TensorProduct.tmul ℤ x y) = f x * v (σ y) :=
  lift_tmul ..


lemma coord_zero_of_colors (f : R →+* S) (v : K →+* S) (x : Over K R)
    (hx : ∀ σ, atColor f v σ x = 0) (i) :
    f (coord (RingOfIntegers.basis K) i x) = 0 := by
  classical
  let d := (integralBasis K).traceDual i
  suffices ∀ y, f (coord (RingOfIntegers.basis K) i y) =
      ∑ σ, atColor f v σ y * v (σ d) by simp [this, hx]
  intro y
  induction y using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ h g => simp [h,g, add_mul, Finset.sum_add_distrib]
  | tmul a b =>
    have h := (integralBasis K).traceDual.traceDual_repr_apply
      (algebraMap (𝓞 K) K b) i
    rw [Basis.traceDual_traceDual, integralBasis_repr_apply] at h
    change _ = Algebra.trace ℚ K ((b : K) * d) at h
    have g := trace_eq_sum_automorphisms (K := ℚ) ((b : K) * d)
    rw [← h] at g
    simpa [mul_assoc, Finset.mul_sum] using congrArg (fun z => f a * v z) g


omit [IsGalois ℚ K] in
lemma regular_ofL (K : Type*) [Field K] [NumberField K] {a : R} (ha : IsRegular a) :
    IsRegular (ofL K a) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  beta_reduce at h
  exact ext (RingOfIntegers.basis K) fun i => ha.left (by
    beta_reduce
    rw [← coord_ofL_mul, ← coord_ofL_mul, h])

lemma dvd_of_color (f : R →+* S) (v : K →+* S)
    (a : R) (ha : IsRegular a) (hker : ∀ r, a ∣ r ↔ f r = 0)
    (b : Gal(K/ℚ) → Over K R) (hp : ∏ σ, b σ = ofL K a)
    (hb : ∀ σ, atColor f v σ (b σ) = 0) (σ) (x) :
    b σ ∣ x ↔ atColor f v σ x = 0 := by
  classical
  constructor
  · rintro ⟨z,rfl⟩; rw [map_mul, hb, zero_mul]
  intro h
  let c := ∏ τ ∈ Finset.univ.erase σ, b τ
  have e : c * b σ = ofL K a := by
    rw [← hp]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  have h' (τ) : atColor f v τ (c * x) = 0 := by
    rw [map_mul]
    by_cases hne : τ = σ
    · subst τ; rw [h,mul_zero]
    obtain ⟨y,hy⟩ : b τ ∣ c := Finset.dvd_prod_of_mem _ (by simp [hne])
    rw [hy,map_mul,hb,zero_mul,zero_mul]

  obtain ⟨z,hz⟩ : ofL K a ∣ c*x :=
    (ofL_dvd (RingOfIntegers.basis K) ..).mpr fun i =>
      (hker _).mpr (coord_zero_of_colors f v _ h' i)
  have hr : IsRegular (c * b σ) := e.symm ▸ regular_ofL K ha
  rw [← e, mul_assoc] at hz
  exact ⟨z,hr.of_mul_left.left hz⟩

end OAI.NumberTheory.RankCircuits.Over
