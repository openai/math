module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid.Statement
public import OAI.NumberTheory.Langlands.FinPlace.Residue
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
import Mathlib.FieldTheory.Finite.Extension

/-!
# Localized good places

Work over the localization of the number ring here, rather than completion,
so the short statement does not need completion data/verification.
Spread to a finite stage, then descend to almost every local ring.
Comparison to the results over the completion by base change.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid
open _root_.NumberField AlgebraicGeometry.Langlands.EtaleTheory CategoryTheory

variable {F : Type} [Field F] [NumberField F] (v : FinPlace F)

open Filter

private theorem units (x : v.asIdeal.primeCompl) : IsUnit (algebraMap (𝓞 F) F x.val) :=
  isUnit_iff_ne_zero.mpr fun h =>
    x.property (IsFractionRing.to_map_eq_zero_iff.mp h ▸ v.asIdeal.zero_mem)

private def origin : RingAt v →ₐ[𝓞 F] F :=
  { IsLocalization.lift (units v) with commutes' := IsLocalization.lift_eq _ }

private theorem injective : Function.Injective (origin v) := by
  apply (IsLocalization.lift_injective_iff (units v)).mpr
  exact fun x y => ⟨fun h => by simpa using congrArg (origin v) h,
    fun h => by rw [IsFractionRing.injective (𝓞 F) F h]⟩

private theorem known (x : F) :
    ∀ᶠ v in cofinite, x ∈ (origin v).range := by
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 F)) x
  have nb := nonZeroDivisors.ne_zero b.property
  have ok : ∀ᶠ v : FinPlace F in cofinite, b.val ∉ v.asIdeal := by
    let I := Ideal.span {b.val}
    have pos : 0 < Ideal.absNorm I :=
      Nat.pos_of_ne_zero (mt (Ideal.absNorm_eq_zero_iff.trans Ideal.span_singleton_eq_bot).mp nb)
    apply (FinPlace.finite_q_le (Ideal.absNorm I)).subset
    intro v hv
    exact Nat.le_of_dvd pos <| Ideal.absNorm_dvd_absNorm_of_le <|
      (Ideal.span_singleton_le_iff_mem _).mpr (not_not.mp hv)
  filter_upwards [ok] with v hv
  let d : v.asIdeal.primeCompl := ⟨b.val, hv⟩
  refine ⟨IsLocalization.mk' _ a d, mul_right_cancel₀ (units v d).ne_zero ?_⟩
  rw [h]
  simpa only [map_mul, AlgHom.commutes] using! congrArg (origin v) (IsLocalization.mk'_spec _ a d)

private theorem known_stage (R : Var.Stage F) :
    ∀ᶠ v in cofinite, ∃ i : R →+* RingAt v, (origin v).toRingHom.comp i = R.inc := by
  obtain ⟨s, hs, e⟩ := Subalgebra.fg_def.mp R.property
  filter_upwards [(eventually_all_finite hs).mpr (fun x _ => known x)] with v h
  let : Algebra ℤ (RingAt v) := Ring.toIntAlgebra _
  let g := (origin v).toRingHom.toIntAlgHom
  have le : R.alg ≤ g.range := e.ge.trans (Algebra.adjoin_le (fun x hx => h x hx))
  let t := AlgEquiv.ofInjective g (injective v)
  exact ⟨t.symm.toRingEquiv.toRingHom.comp (Subalgebra.inclusion le).toRingHom,
    RingHom.ext fun x => congrArg Subtype.val (t.apply_symm_apply ⟨_, le x.property⟩)⟩

theorem models [Var.Spread] (X : Var F) : ∀ᶠ v in cofinite, ∃ Y, Model X v Y := by
  obtain ⟨R, ⟨M⟩⟩ := Var.Spread.model X (𝟙 _)
  filter_upwards [known_stage R] with v hv
  obtain ⟨i, e⟩ := hv
  obtain ⟨b, -⟩ := (M.var.changeOver i).factor M.over e
  exact ⟨_, origin v, b.top, b.sq⟩

open IsLocalRing

private theorem localUnit (x : v.asIdeal.primeCompl) :
    IsUnit (algebraMap (𝓞 F) (integers v.Comp) x.val) := by
  rw [← notMem_maximalIdeal, ← Ideal.mem_comap, v.comap_maximalIdeal]
  exact x.property

def complete : RingAt v →+* integers v.Comp := IsLocalization.lift (localUnit v)

theorem complete_square (i : RingAt v →ₐ[𝓞 F] F) :
    (algebraMap (integers v.Comp) v.Comp).comp (complete v) =
      (algebraMap F v.Comp).comp i.toRingHom := by
  refine IsLocalization.ringHom_ext v.asIdeal.primeCompl (RingHom.ext fun x => ?_)
  simp [complete, IsLocalization.lift_eq, ← IsScalarTower.algebraMap_apply]

@[expose] def reduce : RingAt v →+* resField v.Comp :=
  (residue (integers v.Comp)).comp (complete v)

private theorem onto : Function.Surjective (reduce v) := by
  intro x
  obtain ⟨y, rfl⟩ := v.residueEquiv.surjective x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨algebraMap (𝓞 F) _ z, by
    rw [reduce, complete, RingHom.comp_apply, IsLocalization.lift_eq, v.residueEquiv_mk]⟩

theorem via_residue {K : Type} [Field K] [Finite K] (j : RingAt v →+* K) :
    ∃ i : resField v.Comp →+* K, i.comp (reduce v) = j := by
  have : Finite ((RingAt v) ⧸ RingHom.ker j) :=
    Finite.of_equiv _ j.quotientKerEquivRange.symm.toEquiv
  have := RingHom.ker_isPrime j
  have h : RingHom.ker (reduce v) ≤ RingHom.ker j := by
    rw [ker_eq_maximalIdeal _ (onto v)]
    exact (eq_maximalIdeal <|
      Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)).ge
  obtain ⟨_, r⟩ := (onto v).hasRightInverse
  exact ⟨_, (reduce v).liftOfRightInverse_comp _ r ⟨j, h⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem fields (n : ℕ) (hn : n > 0) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : RingAt v →+* K),
      Nat.card K = v.q ^ n := by
  let k := resField v.Comp
  have hp : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨FiniteField.Extension k (ringChar k) n, inferInstance, inferInstance,
    (algebraMap k _).comp (reduce v), ?_⟩
  rw [FiniteField.natCard_extension, ← v.resCard_comp]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid
