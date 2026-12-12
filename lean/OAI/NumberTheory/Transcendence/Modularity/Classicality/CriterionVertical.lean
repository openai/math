module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionWords
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.DetectionFreedom
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
public import Mathlib.RingTheory.Derivation.Basic
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# Vertical derivation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

open scoped LaurentSeries

abbrev LField := ℂ⸨X⸩

abbrev embed : Series →ₐ[ℂ] LField := HahnSeries.ofPowerSeriesAlg ℤ ℂ

theorem embed_injective : Function.Injective embed :=
  HahnSeries.ofPowerSeries_injective

abbrev unfoldQ : QFunc →ₐ[ℂ] LField := embed.comp (seriesHom 1)

theorem unfoldQ_injective : Function.Injective unfoldQ :=
  embed_injective.comp (seriesHom_injective 1)

variable (N : ℕ)

private def pureSet : Submonoid LField where
  carrier := {x | ∃ (k : ℕ) (f : QFunc), Cov N k f.val ∧ unfoldQ f = x}
  one_mem' := ⟨0, 1, by intro γ _ z; simp, map_one _⟩
  mul_mem' := by
    rintro - - ⟨k,f,hf,rfl⟩ ⟨j,g,hg,rfl⟩
    exact ⟨k+j, f*g, fun γ h z => by
      change f.val (γ • z) * g.val (γ • z) = _ * (f.val z * g.val z)
      rw [hf γ h, hg γ h, pow_add]; ring, map_mul _ _ _⟩

open Polynomial

variable [NeZero N]

private theorem projection (i : ℕ) :
    ∃ T : Module.End ℂ LField, ∀ j : ℕ, ∀ x ∈ Algebra.adjoin ℂ (pureSet N : Set LField),
      T (x * (embed qe)^j) = if j = i then x else 0 := by
  choose A hA using fun z => recover N z (aeval (1:ℂ)).toLinearMap (lcoeff ℂ i)
  let ι : QFunc →ₗ[ℂ] (ℍ → ℂ) := (widthAlgebra 1).val.toLinearMap
  obtain ⟨B,hB⟩ := unfoldQ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr unfoldQ_injective)
  obtain ⟨C,hC⟩ := ι.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨unfoldQ.toLinearMap ∘ₗ C ∘ₗ LinearMap.pi A ∘ₗ ι ∘ₗ B, fun j x hx => ?_⟩
  change x ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (pureSet N : Set LField)) at hx
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy]; split <;> simp
  | smul c x _ h => rw [smul_mul_assoc, map_smul, h]; split <;> simp
  | mem x hx =>
    obtain ⟨k,f,hf,rfl⟩ := hx
    rw [mul_comm, show embed qe = unfoldQ anE from rfl, ← map_pow, ← map_mul]
    have e : LinearMap.pi A (ι (anE^j * f)) = ι (if j = i then f else 0) := by
      ext z
      change A z (E2^j * f.val) = _
      rw [hA z k _ _ hf]
      by_cases h : j = i
      · simp [ι, h]
      · simp [h, Ne.symm h, coeff_X_pow]
    have eb : ∀ y, B (unfoldQ y) = y := LinearMap.congr_fun hB
    have ec : ∀ y, C (ι y) = y := LinearMap.congr_fun hC
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, eb, e, ec]
    split
    · rfl
    · exact map_zero _

def Vertical (D : Derivation ℂ LField LField) : Prop :=
  D (embed qe) = 1 ∧
    ∀ (k : ℕ) (f : QFunc), Cov N k f.val → D (unfoldQ f) = 0

theorem exists_vertical : ∃ D, Vertical N D := by
  let F := IntermediateField.adjoin ℂ (pureSet N : Set LField)
  have tr : Transcendental F (embed qe) := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    rintro ⟨p,pne,van⟩
    obtain ⟨T,hT⟩ := projection N p.natDegree
    have f (i) : T (p.coeff i • (embed qe)^i) =
        if i = p.natDegree then (p.coeff i).val else 0 :=
      hT i _ (p.coeff i).property
    have eq := congrArg T van
    rw [aeval_eq_sum_range] at eq
    simp only [map_sum, f, Finset.sum_ite_eq', Finset.mem_range, lt_add_one,
      ↓reduceIte, map_zero] at eq
    exact leadingCoeff_ne_zero.mpr pne (Subtype.ext eq)
  have ind : AlgebraicIndependent F (fun _ : Unit => embed qe) :=
    algebraicIndependent_unique_type_iff.mpr tr
  obtain ⟨D,hD⟩ := FieldDerivation.derivation_of_independent ind (fun _ => 1)
  refine ⟨D.restrictScalars ℂ, hD (), fun k f hf => ?_⟩
  have mem : unfoldQ f ∈ F :=
    IntermediateField.subset_adjoin ℂ _ ⟨k,f,hf,rfl⟩
  exact D.map_algebraMap ⟨_,mem⟩

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
