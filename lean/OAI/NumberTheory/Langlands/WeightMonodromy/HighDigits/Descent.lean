module

public import OAI.NumberTheory.Langlands.HighDigitsCount
public import OAI.NumberTheory.Langlands.SameRoots
public import OAI.NumberTheory.Langlands.WDSize
public import OAI.NumberTheory.Langlands.FRep.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Descent utilities for high-digit count

Minimal polynomials of endomorphisms and scalar extension; integral
descent with house bounds.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

section

open Polynomial Module TensorProduct

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  (l : Type*) [Field l] [Algebra k l]

theorem aeval_baseChange (A : End k V) (p : k[X]) :
    aeval (A.baseChange l) (p.map (algebraMap k l)) = (aeval A p).baseChange l := by
  change aeval (End.baseChangeHom k l V A) _ = End.baseChangeHom k l V _
  rw [aeval_map_algebraMap, aeval_algHom_apply]

theorem linearIndependent_end_baseChange {ι : Type*} {A : ι → End k V}
    (h : LinearIndependent k A) :
    LinearIndependent (M := End l (l ⊗[k] V)) l (fun i => (A i).baseChange l) := by
  rw [linearIndependent_iff'ₛ] at h ⊢
  intro s f f' hf i hi
  refine sub_eq_zero.mp ((forall_dual_apply_eq_zero_iff k _).mp fun g => ?_)
  rw [map_sub, sub_eq_zero]
  refine h s (fun i => g (f i)) (fun i => g (f' i)) ?_ i hi
  ext x
  have := congrArg (TensorProduct.lid k V) (congrArg (LinearMap.rTensor V g)
    (LinearMap.congr_fun hf ((1 : l) ⊗ₜ x)))
  simpa [LinearMap.sum_apply, smul_tmul'] using this

theorem minpoly_end_baseChange [FiniteDimensional k V] (A : End k V) :
    minpoly l (A.baseChange l) = (minpoly k A).map (algebraMap k l) := by
  have m := minpoly.monic (IsIntegral.of_finite k A)
  apply minpoly.eq_of_linearIndependent _ _ (m.map _) _ (minpoly k A).natDegree
  · rw [m.degree_map, degree_eq_natDegree m.ne_zero]
  · simpa [LinearMap.baseChange_pow] using
      linearIndependent_end_baseChange l (linearIndependent_pow (K := k) A)
  · rw [aeval_baseChange, minpoly.aeval, LinearMap.baseChange_zero]


theorem minpoly_map {k l G : Type} [Field k] [Field l] [Group G] (σ : k →+* l)
    {X : FRep k G} {Y : FRep l G} (h : (X.map σ).Iso Y) (g : G) :
    minpoly l (Y.ρ g) = (minpoly k (X.ρ g)).map σ := by
  obtain ⟨e⟩ := h
  let := σ.toAlgebra
  rw [← e.conj_apply_self]
  refine (minpoly.algEquiv_eq (e.toLinearEquiv.conjAlgEquiv l) _).trans ?_
  exact minpoly_end_baseChange l (X.ρ g)

end

open _root_.NumberField Polynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {ι : AlgClosure ℚ →+* k} {E : IntermediateField ℚ (AlgClosure ℚ)}
  {P : k[X]} {R : ℝ}

theorem descend (hp : P.Monic) (ho : RootsOver ι E P.roots)
    (h : ∀ x ∈ P.roots, IsIntegral ℤ x ∧ AllNormLe x R) :
    ∃ p : Polynomial (𝓞 E), p.Monic ∧
      p.map (ι.comp ((algebraMap E (AlgClosure ℚ)).comp (algebraMap (𝓞 E) E))) = P ∧
      InDisk p R := by
  let f := algebraMap (𝓞 E) E
  let g := (algebraMap E (AlgClosure ℚ)).comp f
  have hl : P ∈ lifts (ι.comp g) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨x, hx, hi, hc⟩ := ho.coeff_integral hp (IsAlgClosed.splits _) (fun y hy ↦ (h y hy).1) n
    exact ⟨⟨⟨x, hx⟩, (isIntegral_algHom_iff (E.val.restrictScalars ℤ)
      (E.val.restrictScalars ℤ).injective).mp hi⟩, hc.symm⟩
  obtain ⟨p, rfl, -, m⟩ := lifts_and_degree_eq_and_monic hl hp
  refine ⟨p, m, rfl, fun σ a ha ↦ ?_⟩
  let := σ.toAlgebra
  let j : AlgClosure ℚ →ₐ[E] ℂ := IsAlgClosed.lift
  have e : j.toRingHom.comp g = σ.comp f :=
    RingHom.ext fun _ ↦ j.commutes _
  have s := IsAlgClosed.splits (p.map g)
  have hm : a ∈ ((p.map g).map j.toRingHom).roots := by
    rw [map_map, e, mem_roots (m.map _).ne_zero]
    exact ha
  rw [s.roots_map, Multiset.mem_map] at hm
  obtain ⟨x, hx, rfl⟩ := hm
  have hι : ι x ∈ (p.map (ι.comp g)).roots := by
    rw [← map_map, s.roots_map]
    exact Multiset.mem_map.mpr ⟨x, hx, rfl⟩
  exact (((allNormLe_map_iff ι).mp (h _ hι).2).map j).norm_le

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits
