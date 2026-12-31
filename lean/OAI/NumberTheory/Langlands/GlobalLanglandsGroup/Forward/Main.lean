module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Result
public import OAI.NumberTheory.Langlands.Det
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroupLevel
import OAI.NumberTheory.Langlands.UOpsDual
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-! Manufacturing ex:main from preliminary matches. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Langlands Langlands.Extensions

open _root_.Filter Langlands.URep.Class

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [Stabilizers K] [HasPicard K]

attribute [local instance] canonical in
theorem main_of_matches [SmallKernels K] [PrimeDistribution K] [PicardFrob K] [Picard K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {n : ℕ} [NeZero n]
    (h : ∀ π : UCusp F n, ∃ x : URep.Class (ZF K ι),
      MatchesX K ι π x ∧ x.Simple ∧ x.dim = n)
    (π : UCusp F n)
    (hd : ∀ᶠ v in cofinite,
      (π.satake v).prod = π.central.localComponent v (uniformizer _))
    (hs : ∀ᶠ v in cofinite, π.dual.satake v = (π.satake v).map (·⁻¹))
    (ht : ∀ (χ : HeckeChar F) (hχ : χ.IsUnitary), ∀ᶠ v in cofinite,
      (π.twist χ hχ).satake v =
        (π.satake v).map ((χ.localComponent v (uniformizer _) : ℂ) * ·)) :
    MainAt K ι π := by
  have cx (π : UCusp F n) :
      MatchesX K ι π (xRep K ι π) ∧ (xRep K ι π).Simple ∧ (xRep K ι π).dim = n := by
    obtain ⟨x, hx, hi, hn⟩ := h π
    have hc := (matches_canonical K ι π ⟨_, hx.dual⟩).asX
    have he : xRep K ι π = x := hc.unique hx
    rw [he]
    exact ⟨hx, hi, hn⟩
  obtain ⟨hx, hi, hn⟩ := cx π
  refine ⟨hi, hn, hx, levels_urep (xRep K ι π).urep, hx.unique_degree,
    hx.det hd, ?_, fun χ hχ ↦ ?_, centered_of_det hi (hx.det hd)⟩
  · apply (cx π.dual).1.unique
    filter_upwards [hx, hs] with v hv hdual f hf
    rw [roots_dual, hv _ hf, hdual]
  · apply (cx (π.twist χ hχ)).1.unique
    filter_upwards [hx, ht χ hχ, PicardFrob.eventually (K := K) ι χ]
      with v hv htw hp f hf
    erw [mul_comm, roots_mul, roots_lineUnit, Multiset.singleton_tensor, hv _ hf, htw, ← hp f hf]
    rfl

attribute [local instance] canonical in
theorem HasMatches.main [SmallKernels K] [PrimeDistribution K] [PicardFrob K] [Picard K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (h : HasMatches K ι)
    {n : ℕ} [NeZero n] (π : UCusp F n)
    (hd : ∀ᶠ v in cofinite,
      (π.satake v).prod = π.central.localComponent v (uniformizer _))
    (hs : ∀ᶠ v in cofinite, π.dual.satake v = (π.satake v).map (·⁻¹))
    (ht : ∀ (χ : HeckeChar F) (hχ : χ.IsUnitary), ∀ᶠ v in cofinite,
      (π.twist χ hχ).satake v =
        (π.satake v).map ((χ.localComponent v (uniformizer _) : ℂ) * ·)) :
    MainAt K ι π := by
  exact main_of_matches (fun τ => h τ) π hd hs ht

theorem corr_of_main [HasCoeff K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {N : ℕ∞}
    (h : ∀ {n : ℕ} [NeZero n], n ≤ N → ∀ π : UCusp F n, MainAt K ι π) :
    WeakCorrTo K ι N ∧ TwistTo K ι N := by
  have e {n : ℕ} (π : UCusp F n) :
      coeff K ι π = (xRep K ι π).dual := by rw [xRep, dual_dual]
  constructor
  · constructor <;> intro n _ hn π
    · rw [e, simple_dual]
      exact (h hn π).simple
    · rw [e, dim_dual, (h hn π).dim]
    · rw [e, e π, (h hn π).dual]
    · filter_upwards [(h hn π).satake] with v hv f hf
      rw [e, roots_dual, ← roots_inv, inv_inv, hv _ hf]
  · constructor <;> intro n _ hn π
    · intro z
      rw [e, det_dual, (h hn π).det, map_inv (picard K ι), picardGeom_apply]
    · intro χ hχ
      rw [e, e π, (h hn π).twist, dual_mul]
      congr 1
      apply char_injective
      funext z
      erw [char_dual, char_lineUnit, char_lineUnit]
      change (χ (picard K ι z⁻¹) : ℂ) = χ (picardGeom K ι z)
      rw [map_inv (picard K ι), picardGeom_apply]

theorem result_of_main [HasCoeff K]
    (h : ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] (π : UCusp F n), MainAt K ι π) : Result K := by
  have hc {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
      WeakCorrTo K ι ⊤ ∧ TwistTo K ι ⊤ := corr_of_main fun _ π => h ι π
  exact ⟨⟨fun ι => (hc ι).1⟩, ⟨fun ι => (hc ι).2⟩, h⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
