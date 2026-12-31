module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.LocalBasic
import OAI.NumberTheory.Langlands.EulerBounds
import OAI.ArithmeticGeometry.Langlands.ArchKernel.Block
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge

import OAI.NumberTheory.Langlands.UDual.CasimirBasic
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.LieInstance
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Casimir bound for shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Complex

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]

private theorem line_estimate (u : Multiplicative ℝ →ₜ* G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (x : Multiplicative ℝ) (v : ρ.Space),
      ‖ρ.act (u x) v - v‖ ≤ |x.toAdd| * (C * Real.sqrt ρ.casimir) * ‖v‖ := by
  obtain ⟨X,h⟩ := LieAlg.exists_exp_smul u
  refine ⟨‖X‖, norm_nonneg X, fun ρ x v => ?_⟩
  have hx : u x = LieAlg.exp (x.toAdd • X) := h _
  rw [hx, ← mul_assoc _ ‖X‖, ← Real.norm_eq_abs, ← norm_smul]
  exact ρ.norm_act_exp_sub_le _ _

private theorem line_frequency (u : Multiplicative ℝ →ₜ* G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (s : ℂ),
      (∀ x : ℝ, exp (s*x) ∈ ρ.val.toParam.roots (u (.ofAdd x))) →
      ‖s‖ ≤ C * Real.sqrt ρ.casimir := by
  obtain ⟨C,hC,h⟩ := line_estimate u
  refine ⟨C,hC, fun ρ s hs => ?_⟩
  have hd : HasDerivAt (fun x : ℝ => exp (s*x)) s 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul s).cexp
  refine (congrArg norm hd.deriv).symm.le.trans ?_
  apply norm_deriv_le_of_lip' (by positivity)
  refine Filter.Eventually.of_forall (fun x => ?_)
  have he : Module.End.HasEigenvalue (ρ.act (u (.ofAdd x))) (exp (s*x)) := by
    have := hs x
    rw [URep.Class.toParam, URep.toParam, FRep.roots_toParam, FRep.roots, FRep.charpoly,
      Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero] at this
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact this
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  have hv' := h ρ (.ofAdd x) v
  rw [hv.apply_eq_smul, ← show (exp (s*x) - 1) • v = _ from
    (sub_smul _ _ _).trans (congrArg _ (one_smul ℂ _)), norm_smul] at hv'
  simpa [mul_comm] using le_of_mul_le_mul_right hv' (norm_pos_iff.mpr hv.2)

section Arch

open LocalWeil ArithmeticGeometry.Langlands.ArchKernel

variable {A : Type} [NontriviallyNormedField A] [LocalFld A] [IsArch A]
    (πA : LocalWeil A →ₜ* G)

private theorem weight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (m : ℤ) (s : ℂ),
      (m,s) ∈ (ρ.val.toParam.comp πA).weights (archEmb A) →
      ‖s‖ + m.natAbs ≤ C * Real.sqrt ρ.casimir := by
  let e : Multiplicative ℝ →ₜ* Circle :=
    { toFun := fun x => Circle.exp x.toAdd
      continuous_toFun := Circle.exp.continuous
      map_one' := Circle.exp_zero
      map_mul' := fun _ _ => Circle.exp_add _ _ }
  let f := πA.comp (sheet A)
  obtain ⟨C₁,hC₁,h₁⟩ := line_frequency (f.comp (.inl ..))
  obtain ⟨C₂,hC₂,h₂⟩ := line_frequency ((f.comp (.inr ..)).comp e)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ρ m s h => ?_⟩
  have hw (x : ℝ) (u : Circle) :
      (u : ℂ)^m * exp (s*x) ∈ ρ.val.toParam.roots (πA (ofComplex A (shell x u))) := by
    rw [← Param.roots_comp, Param.roots_ofComplex]
    exact Multiset.mem_map.mpr ⟨_, h, weight_shell m s x u⟩
  rw [add_mul]
  apply add_le_add
  · refine h₁ _ _ fun x => ?_
    simpa using! hw x 1
  · have hn : (m.natAbs : ℝ) = ‖(m : ℂ) * I‖ := by simp
    rw [hn]
    refine h₂ _ _ fun x => ?_
    rw [mul_assoc, mul_comm I, exp_int_mul]
    simpa [Circle.coe_exp] using! hw 0 (Circle.exp x)

private theorem block_weight (b : ArchBlock) (μ : ℂ) (h : μ ∈ b.shifts) :
    ∃ m s, (m,s) ∈ b.weights ∧ ‖μ‖ ≤ (‖s‖ + m.natAbs) + 1 := by
  have aux (s : ℂ) (n : ℕ) (hs : μ = s + n/2 ∨ μ = s + n/2 + 1) :
      ‖μ‖ ≤ ‖s‖ + n + 1 := by
    have h₁ := norm_add_le s (n/2 : ℂ)
    rw [norm_div, norm_natCast, norm_ofNat] at h₁
    have h₂ := norm_add_le (s + n/2) 1
    rw [norm_one] at h₂
    rcases hs with rfl|rfl <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  cases b with
  | real e s =>
    refine ⟨0,s,by simp [ArchBlock.weights], ?_⟩
    apply aux
    fin_cases e <;> simp [ArchBlock.shifts] at h <;> simp [h]
  | plane k s =>
    refine ⟨k.val,s,by simp [ArchBlock.weights], aux _ _ ?_⟩
    simpa [ArchBlock.shifts] using h
  | complex m s =>
    refine ⟨m,s,by simp [ArchBlock.weights], aux _ _ ?_⟩
    simpa [ArchBlock.shifts] using h

private theorem shift_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (μ : ℂ),
      μ ∈ (ρ.val.toParam.comp πA).shifts →
      ‖μ‖ ≤ C * Real.sqrt ρ.casimir + 1 := by
  obtain ⟨C,hC,h⟩ := weight_bound πA
  refine ⟨C,hC, fun ρ μ hμ => ?_⟩
  obtain ⟨b,hb,hμ⟩ := Multiset.mem_bind.mp hμ
  obtain ⟨m,s,hms,le⟩ := block_weight b μ hμ
  refine le.trans (add_le_add_left (h ρ m s ?_) _)
  rw [Param.weights_archEmb]
  exact Multiset.mem_bind.mpr ⟨_,hb,hms⟩

end Arch

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [FullLocal K] [FullLocalBasic K] [PrimeDistribution K]

theorem uniformLaw : UniformLaw K where
  bound {F} _ _ {ι} {_} _ _ _ π := by
    obtain ⟨C,hC⟩ := Param.unitary_conductor_level π
    choose M hM h using fun v : NumberField.InfinitePlace F =>
      shift_bound (π.comp (Prolong.std K ι v).locInf)
    let D := max C (max 1 (∑ v, M v))
    have hd : 1 ≤ D := le_trans (le_max_left ..) (le_max_right ..)
    refine ⟨D, lt_of_lt_of_le zero_lt_one hd, fun ρ =>
      ⟨(hC ρ.val).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)),
        fun μ hμ => ?_⟩⟩
    obtain ⟨v,_,hv⟩ := Multiset.mem_sum.mp hμ
    rw [URep.Class.euler, Param.fullEuler_arch, ρ.val.toParam_comp, Param.comp_comp] at hv
    have hm : M v ≤ D :=
      le_trans (Finset.single_le_sum (fun i _ => hM i) (Finset.mem_univ v))
        (le_trans (le_max_right ..) (le_max_right ..))
    refine (h v ρ μ hv).trans ?_
    rw [add_comm 1, mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _)) hd

end OAI.NumberTheory.Langlands.HeckeLFunctions
