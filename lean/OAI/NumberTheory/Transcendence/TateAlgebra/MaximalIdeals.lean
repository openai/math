module

public import OAI.NumberTheory.Transcendence.TateAlgebra.Affinoid
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Maximal ideals and points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {s : Flavor} {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {ι : Type} [Finite ι]

section

variable {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma max_ker (x : A →ₐ[K] Ω) : (RingHom.ker x).IsMaximal := by
  let := x.toRingHom.toAlgebra
  have : IsScalarTower K A Ω := .of_algebraMap_eq fun k => (x.commutes k).symm
  have := Algebra.IsIntegral.tower_top (S := A) (T := Ω) K
  exact Ideal.IsMaximal.under A (⊥ : Ideal Ω)

lemma Aff.finite_range (h : Aff s K A) (x : A →ₐ[K] Ω) : FiniteDimensional K x.range := by
  have := h.finite_max _ (max_ker x)
  let f := Ideal.Quotient.liftₐ (RingHom.ker x) x.rangeRestrict (fun _ h => Subtype.ext h)
  exact Module.Finite.of_surjective f.toLinearMap
    (.of_comp (g := Ideal.Quotient.mk _) x.rangeRestrict_surjective)

omit [Algebra.IsAlgebraic K Ω] in
lemma Aff.exists_ker (h : Aff s K A) [IsAlgClosed Ω] (m : Ideal A) (hm : m.IsMaximal) :
    ∃ x : A →ₐ[K] Ω, RingHom.ker x = m := by
  have := h.finite_max m hm
  let := Ideal.Quotient.field m
  let x : A ⧸ m →ₐ[K] Ω := IsAlgClosed.lift
  exact ⟨x.comp (Ideal.Quotient.mkₐ _ m),
    (RingHom.ker_comp_of_injective (Ideal.Quotient.mk m)
      (f := x.toRingHom) x.injective).trans Ideal.mk_ker⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma conjugate [IsAlgClosed Ω] (x y : A →ₐ[K] Ω) (h : RingHom.ker x ≤ RingHom.ker y) :
    ∃ σ : Ω ≃ₐ[K] Ω, σ.toAlgHom.comp x = y := by
  have := max_ker x
  let := Ideal.Quotient.field (RingHom.ker x)
  let f := Ideal.Quotient.liftₐ (RingHom.ker x) x (fun _ => id)
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K (A ⧸ RingHom.ker x) Ω := .of_algebraMap_eq fun k => (f.commutes k).symm
  have := Algebra.IsIntegral.tower_top (S := A ⧸ RingHom.ker x) (T := Ω) K
  obtain ⟨σ,hσ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E := Ω) (Ideal.Quotient.liftₐ (RingHom.ker x) y (fun _ ha => h ha))

  exact ⟨.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ),
    AlgHom.ext (fun a => DFunLike.congr_fun hσ (Ideal.Quotient.mk _ a))⟩

omit [Algebra.IsAlgebraic K Ω] in
lemma Aff.isUnit [IsAlgClosed Ω] (h : Aff s K A) {a : A} (ha : ∀ x : A →ₐ[K] Ω, x a ≠ 0) :
    IsUnit a := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra h'
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ h'
  obtain ⟨x,rfl⟩ := h.exists_ker (Ω := Ω) m hm
  exact ha x ((Ideal.span_singleton_le_iff_mem _).mp le)

end

section

variable {Ω : Type} [NormedField Ω] [NormedAlgebra K Ω]

omit [IsUltrametricDist K] [CompleteSpace K] in
lemma norm_algHom_le_of_continuous {R : Type} [NormedCommRing R] [NormOneClass R] [NormedAlgebra K R]
    (p : R →ₐ[K] Ω) (cp : Continuous p) (x : R) :
    ‖p x‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra! h
  have px := norm_pos_iff.mpr hx
  let l : R →L[K] Ω := ⟨p.toLinearMap, cp⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖l‖ (one_lt_div px |>.mpr h)
  rw [div_pow, lt_div_iff₀ (pow_pos px _)] at hn
  apply hn.not_ge
  rw [← norm_pow, ← map_pow]
  exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))

omit [IsUltrametricDist K] in
lemma norm_conj [Algebra.IsAlgebraic K Ω] (σ : Ω ≃ₐ[K] Ω) (x : Ω) : ‖σ x‖ = ‖x‖ := by
  have le (τ : Ω ≃ₐ[K] Ω) (a : Ω) : ‖τ a‖ ≤ ‖a‖ := by
    let E := IntermediateField.adjoin K {a}
    have := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K) a)
    exact norm_algHom_le_of_continuous (τ.toAlgHom.comp E.val)
      ((τ.toAlgHom.comp E.val).toLinearMap.continuous_of_finiteDimensional)
      ⟨a, IntermediateField.mem_adjoin_simple_self K a⟩
  exact le_antisymm (le σ _) (by simpa using le σ.symm (σ x))

namespace Flavor

omit [Finite ι] [CompleteSpace K] in
instance : NormOneClass (s.Ball ι K) where
  norm_one := by rw [← s.norm_incl,map_one,norm_one]

variable [Algebra.IsAlgebraic K Ω]

lemma point_cont (p : s.Ball ι K →ₐ[K] Ω) : Continuous p := by
  have := Aff.ball.finite_range p
  refine continuous_subtype_val.comp (f := p.rangeRestrict) ?_
  let b := Module.finBasis K p.range
  have : Continuous (fun f => ∑ i, b.coord i (p.rangeRestrict f) • b i) :=
    continuous_finsetSum _ (fun i _ =>
      (s.testsContinuous _ p.rangeRestrict _).smul continuous_const)
  simpa using this

lemma point_le (p : s.Ball ι K →ₐ[K] Ω) (f : s.Ball ι K) :
    ‖p f‖ ≤ ‖f‖ :=
  norm_algHom_le_of_continuous p (s.point_cont p) _

/-- Coordinates are bounded. -/
lemma point_norm (p : s.Ball ι K →ₐ[K] Ω) (i) : ‖p (s.X i)‖ ≤ 1 :=
  (s.point_le p _).trans (s.norm_X i).le

lemma point_ext {p q : s.Ball ι K →ₐ[K] Ω} (h : ∀ i, p (s.X i) = q (s.X i)) : p = q := by
  have e : p.comp s.poly = q.comp s.poly := MvPolynomial.algHom_ext (by simpa)
  exact AlgHom.ext fun f => s.poly_dense.induction_on f
    (isClosed_eq (s.point_cont p) (s.point_cont q)) (DFunLike.congr_fun e)

variable (s) [IsUltrametricDist Ω]

/-- All bounded tuples give points. -/
lemma exists_point (x : ι → Ω) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ p : s.Ball ι K →ₐ[K] Ω, ∀ i, p (s.X i) = x i := by
  let E := IntermediateField.adjoin K (Set.range x)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : CompleteSpace E := FiniteDimensional.complete K E
  let y i : E := ⟨x i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have b i : ‖y i‖ ≤ (1 : Radius) := hx i
  exact ⟨E.val.comp ((T.eval b).comp s.incl), fun i => by
    exact congrArg E.val ((congrArg (T.eval b) (s.incl_X i)).trans (T.eval_X b i))⟩

end Flavor

end

end OAI.NumberTheory.Transcendence.TateAlgebra
