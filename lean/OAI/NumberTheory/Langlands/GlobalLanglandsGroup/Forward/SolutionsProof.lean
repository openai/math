module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Solutions
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.CenteredMatch.Centered
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Result

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Recovery
import OAI.NumberTheory.Langlands.GlobalLanglandsGroupLevel
import OAI.NumberTheory.Langlands.UOpsRoots

/-! All solutions theorem. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K] [HasCoeff K] [HasPicard K]
  {n : ℕ} {π : UCusp F n}

theorem MainAt.toMatch (h : MainAt K ι π) (hc : π.Centered) :
    CenteredMatch n π.satake (xRep K ι π).rep where
  simple := h.simple
  continuous := (xRep K ι π).urep.isContinuous_rep
  dim := (xRep K ι π).urep.dim_rep.trans h.dim
  centered t := ((xRep K ι π).urep.ρ_eq_one_iff_act _).mp (h.centered hc t)
  matches' := by rw [URep.Class.roots_rep]; exact h.satake

variable [PrimeDistribution K]

theorem MainAt.solutions (h : MainAt K ι π) (hc : π.Centered) [NeZero n] :
    SolutionsAt K ι π := by
  have hx := h.toMatch hc
  obtain ⟨w,hw⟩ := hx.hasVolume
  refine ⟨hx.hasVolume, fun _ h ↦ hx.injective h, hx.detMap_iff, ?_, ?_⟩
  · intro m hm
    obtain ⟨ℓ,rfl⟩ := (hx.detMap_iff w hw m).mpr hm
    exact hx.detMap_bounded w ℓ
  · intro m hm
    obtain ⟨ℓ,rfl⟩ := (hx.detMap_iff w hw m).mpr hm
    exact hx.detMap_time w ℓ

theorem Result.solutions (h : Result K) : Solutions K := by
  intro F _ _ ι n hn π hc
  have : NeZero n := ⟨by omega⟩
  exact (h.main ι π).solutions hc

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
