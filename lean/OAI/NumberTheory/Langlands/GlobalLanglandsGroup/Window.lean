module

public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.SatakeEq.HasWindows.FrobSpan
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs

import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.URepBasic

/-! Application of Frobenius span principle to prime distribution. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open SatakeEq _root_.Filter

variable [Stabilizers K] [PrimeDistribution K]

theorem windows {S : Set (FinPlace F)} (hS : S ∈ degreeOne F) :
    HasWindows {f | ∃ v ∈ S, f ∈ frobs K ι v} := by
  apply HasWindows.of_filter atTop (fun t : ℝ ↦ (Multiplicative.ofAdd (-t), 1))
  intro U ho hn
  filter_upwards [PrimeDistribution.hits ι ho hn hS]
  rintro t ⟨v, hv, f, hf, hm⟩
  exact ⟨f, ⟨v,hv,hf⟩, hm⟩

variable {K ι}

theorem tuple_mem_frob_span {J : Type*} [Finite J] (X : J → FRep ℂ (ZF K ι))
    (hc : ∀ i, (X i).IsContinuous) {S : Set (FinPlace F)} (hS : S ∈ degreeOne F)
    (g : ZF K ι) :
    (fun i ↦ (X i).ρ g) ∈ Submodule.span ℂ
      ((fun x i ↦ (X i).ρ x) '' {f | ∃ v ∈ S, f ∈ frobs K ι v}) :=
  (windows K ι hS).tuple_mem_span X hc g

theorem char_eq_of_frobs {X Y : FRep ℂ (ZF K ι)} (hx : X.IsContinuous) (hy : Y.IsContinuous)
    (h : ∀ᶠ v in degreeOne F, ∀ f ∈ frobs K ι v, X.char f = Y.char f) :
    X.char = Y.char :=
  (windows K ι h).char_eq hx hy fun _ ⟨_,hv,hf⟩ ↦ hv _ hf

variable {x y : URep.Class (ZF K ι)}

theorem urep_eq_of_frobs
    (h : ∀ᶠ v in degreeOne F, ∀ f ∈ frobs K ι v, x.char f = y.char f) :
    x = y := by
  apply URep.Class.char_injective
  change x.urep.char = y.urep.char
  rw [← x.urep.char_rep, ← y.urep.char_rep]
  refine char_eq_of_frobs x.urep.isContinuous_rep y.urep.isContinuous_rep ?_
  rw [x.urep.char_rep, y.urep.char_rep]
  exact h

theorem urep_eq_of_frobs_inv
    (h : ∀ᶠ v in degreeOne F, ∀ f ∈ frobs K ι v, x.char f⁻¹ = y.char f⁻¹) :
    x = y := by
  have e : x.dual = y.dual := urep_eq_of_frobs (by simpa using h)
  simpa using congrArg URep.Class.dual e

variable {J : Type*} [Fintype J]

theorem sum_char_eq_zero (x : J → URep.Class (ZF K ι)) (c : J → ℂ)
    (h : ∀ᶠ v in degreeOne F, ∀ f ∈ frobs K ι v, ∑ j, c j * (x j).char f = 0)
    (g) :
    ∑ j, c j * (x j).char g = 0 := by
  have e := (windows K ι h).sum_char_eq_zero (fun j ↦ (x j).urep.rep)
    (fun j ↦ (x j).urep.isContinuous_rep) c
  simp only [URep.char_rep] at e
  exact e (fun _ ⟨_,hv,hf⟩ ↦ hv _ hf) g

theorem sum_char_eq_zero_inv (x : J → URep.Class (ZF K ι)) (c : J → ℂ)
    (h : ∀ᶠ v in degreeOne F, ∀ f ∈ frobs K ι v, ∑ j, c j * (x j).char f⁻¹ = 0)
    (g) :
    ∑ j, c j * (x j).char g = 0 := by
  simpa using sum_char_eq_zero (fun j ↦ (x j).dual) c (by simpa using h) g⁻¹

theorem independent_frobs_inv (x : J → UDual (ZF K ι)) (hx : Function.Injective x) (c : J → ℂ)
    (h : ∀ᶠ v in degreeOne F, ∀ f ∈ frobs K ι v, ∑ j, c j * (x j).char f⁻¹ = 0) :
    ∀ j, c j = 0 := by
  apply Fintype.linearIndependent_iff.mp (UDual.linearIndependent_char.comp x hx) c
  ext g : 1
  rw [Finset.sum_apply]
  exact sum_char_eq_zero_inv (fun j ↦ (x j).val) c h g

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
