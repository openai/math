module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.SatakeEq.HasWindows.Windows

import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.SatakeEq.HasWindows.FrobSpan

/-! Frobenius strong multiplicity one (consequences). -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace LocSM1

open _root_.Filter SatakeEq

variable [HasLoc K] [LocSM1 K]

lemma windows {S : Set (FinPlace F)} (hS : S ∈ degreeOne F) :
    HasWindows {z | ∃ v ∈ S, ∃ g, g * aFrob K ι v * g⁻¹ = z} := by
  apply HasWindows.of_filter atTop (fun t : ℝ ↦ (Multiplicative.ofAdd (-t), 1))
  intro U ho hn
  filter_upwards [hits ι hS ho hn]
  rintro t ⟨v, hv, g, hg⟩
  exact ⟨_, ⟨v, hv, g, rfl⟩, hg⟩

variable {K ι} {J : Type*} [Fintype J]

theorem sum_char_aFrob (P : J → Param (ZF K ι)) (c : J → ℂ)
    (h : ∀ᶠ v in degreeOne F, ∑ j, c j * (P j).char (aFrob K ι v) = 0)
    (z) : ∑ j, c j * (P j).char z = 0 := by
  have key := (windows K ι (S := {v | ∑ j, c j * (P j).char (aFrob K ι v) = 0}) h)
    |>.sum_char_eq_zero (fun j ↦ (P j).rep) (fun j ↦ (P j).isContinuous_rep) c
  simp only [Param.char_rep] at key
  refine key ?_ z
  rintro _ ⟨v, hv, g, rfl⟩
  simp_rw [Param.char_conj]
  exact hv

theorem sum_char_gFrob (P : J → Param (ZF K ι)) (c : J → ℂ)
    (h : ∀ᶠ v in degreeOne F, ∑ j, c j * (P j).char (gFrob K ι v) = 0)
    (z) : ∑ j, c j * (P j).char z = 0 := by
  simpa using sum_char_aFrob (fun j ↦ (P j).dual) c h z⁻¹

variable {P Q : Param (ZF K ι)}

theorem ext_aFrob (h : ∀ᶠ v in degreeOne F, P.char (aFrob K ι v) = Q.char (aFrob K ι v)) :
    P = Q := by
  apply Param.ext
  funext z
  have := sum_char_aFrob ![P, Q] ![1, -1]
    (by filter_upwards [h] with v hv; simp [Fin.sum_univ_two, hv]) z
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using this

theorem ext_gFrob (h : ∀ᶠ v in degreeOne F, P.char (gFrob K ι v) = Q.char (gFrob K ι v)) :
    P = Q := by
  have he : P.dual = Q.dual := ext_aFrob h
  simpa using congrArg Param.dual he

theorem ext (h : ∀ᶠ v in degreeOne F, P.gFrobRoots v = Q.gFrobRoots v) :
    P = Q := by
  apply ext_gFrob
  filter_upwards [h] with v hv
  simpa [Param.gFrobRoots] using congrArg Multiset.sum hv

end LocSM1
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
