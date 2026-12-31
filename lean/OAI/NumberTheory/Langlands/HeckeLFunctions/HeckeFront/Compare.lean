module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront.FrontGRH
public import OAI.NumberTheory.Langlands.HeckeChar.OpenStrip
import OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront.Adele
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.HeckeChar.EulerGrowth
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Hecke GRH front end argument
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront

open Langlands

open _root_.NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

open Langlands.LocalFld

private theorem norm_unif (v : FinPlace K) :
    ‖(unit v (uniformizer v.Comp)).val‖ = (v.q : ℝ)⁻¹ := by
  rw [show ∀ x, ‖(unit v x).val‖ = modulus v.Comp x from fun _ => fin_mod v _,
    coe_modulus_uniformizer, FinPlace.resCard_comp]

private theorem unit_norm (v : FinPlace K) (x : v.Compˣ) :
    ‖(unit v x).val‖ = ‖x.val‖ ^ absDegree v.Comp := by
  rw [← coe_modulus]
  exact fin_mod v _

open scoped Classical

private theorem factor
    (χ : (AdeleRing (𝓞 K) K)ˣ →ₜ* ℂˣ) (η : HeckeChar K)
    (h : ∀ x, χ (idele K x) = η (IdeleClass.mk K x))
    (v : FinPlace K) (s : ℂ) (π : (v.adicCompletion K)ˣ)
    (hπ : ‖π.val‖ = (v.q : ℝ)⁻¹) :
    (if (η.localComponent v).Unramified then
        (1 - (η.localComponent v (uniformizer v.Comp) : ℂ) * (v.q : ℂ) ^ (-s))⁻¹
      else 1) =
      (if ∀ x, ‖Units.val x‖ = 1 → χ (put v x) = 1 then
        (1 - (χ (put v π) : ℂ) * (v.q : ℂ) ^ (-s))⁻¹
      else 1) := by
  have E x : χ (put v (unit v x)) = η.localComponent v x := by rw [put_unit, h]; rfl
  have I : (∀ x, ‖Units.val x‖ = 1 → χ (put v x) = 1) ↔
      (η.localComponent v).Unramified := by
    rw [(unit v).surjective.forall]
    simp only [unit_norm, pow_eq_one_iff_of_nonneg (norm_nonneg _) (absDegree_pos _).ne', E]
    rfl
  obtain ⟨x, rfl⟩ := (unit v).surjective π
  simp only [I, E]
  split
  · rename_i H
    rw [← norm_unif v, unit_norm, unit_norm] at hπ
    rw [H.eq_of_norm_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
      (absDegree_pos _).ne').mp hπ)]
  · rfl

theorem of_openStrip
    (h : ∀ (F : Type) [Field F] [NumberField F] (η : HeckeChar F),
      η.IsUnitary → η.euler.GRH ∧ η.OpenStrip) : HeckeGRH := by
  intro K _ _ χ hu hp
  let η : HeckeChar K := IdeleClass.lift (χ.comp (idele K)) fun x => by
    change χ (idele K (Idele.principal K x)) = 1
    rw [principal, hp]
  have H x : χ (idele K x) = η (IdeleClass.mk K x) := rfl
  have hη : η.IsUnitary := by
    intro x
    obtain ⟨x, rfl⟩ := IdeleClass.mk_surjective K x
    exact hu (idele K x)
  obtain ⟨g,o⟩ := h K η hη
  refine ⟨put, η.euler.L, put_spec, fun v => ⟨_, norm_unif v⟩,
    fun s hs => ?_, o.meromorphic, fun s h₁ h₂ => ⟨o.analytic _ ⟨h₁, h₂⟩, o.zeros s h₁ h₂⟩⟩
  have nz : η.euler.L s ≠ 0 :=
    g.continuation.L_ne_zero (η.tempered hη).growth (by simpa using hs)
  refine ⟨Mer.analyticAt_of_ne_zero nz, nz, fun π hπ => ?_⟩
  convert o.hasProd s hs using 1
  ext v
  exact (factor χ η H v s _ (hπ v)).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront
