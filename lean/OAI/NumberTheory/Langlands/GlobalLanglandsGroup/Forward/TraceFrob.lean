module

public import OAI.NumberTheory.Langlands.ParamBasic
public import OAI.NumberTheory.Langlands.SatakeEq.Defs
public import OAI.NumberTheory.Langlands.Prime

import OAI.NumberTheory.Langlands.Newton
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Window
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.TraceParam

/-! Satake solution insertion equations yield a preliminary parameter. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Extensions

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K] [PrimeDistribution K]

open _root_.Filter SatakeEq Module

variable {n : ℕ} [NeZero n] {Y : Fin n → FRep ℂ (ZF K ι)}
  {W : Type} [AddCommGroup W] [Module ℂ W]

theorem param_frob (S : FinPlace F → Multiset ℂ)
    (card : ∀ᶠ v in cofinite, (S v).card = n)
    (hs : ∀ i, (Y i).Simple) (hc : ∀ i, (Y i).IsContinuous)
    (ins : ∀ i, End ℂ (Y i) →ₐ[ℂ] End ℂ W)
    (cm : Pairwise fun i j ↦ ∀ a b, Commute (ins i a) (ins j b))
    (w : W) (hw : w ≠ 0)
    (he : ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, ∀ a ∈ firstPowers n,
      ∑ i, ins i ((Y i).ρ (f ^ a)) w = (S v).zpowerSum a • w) :
    ∃ P : Param (ZF K ι), P.dim = n ∧ ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v,
      P.roots f = S v := by
  let R g i := (Y i).ρ g
  let D := (LinearMap.applyₗ w).comp
    (∑ i, (ins i).toLinearMap.comp (LinearMap.proj i))
  have DR g : D (R g) = (∑ i, ins i ((Y i).ρ g)) w := by
    rw [LinearMap.comp_apply, LinearMap.sum_apply]
    rfl
  let p := Submodule.span ℂ {w}
  have line g : (∑ i, ins i ((Y i).ρ g)) w ∈ p := by
    rw [← DR]
    change R g ∈ p.comap D
    refine SetLike.le_def.mp (Submodule.span_le.mpr ?_)
      (tuple_mem_frob_span Y hc (degreeOne_le_cofinite he) g)
    rintro _ ⟨f,⟨v,hv,hf⟩,rfl⟩
    change D (R f) ∈ p
    have h := hv f hf 1 ⟨le_rfl, by exact_mod_cast NeZero.one_le⟩
    rw [zpow_one] at h
    rw [DR, LinearMap.sum_apply, h]
    exact p.smul_mem _ (Submodule.subset_span rfl)
  obtain ⟨P,hP⟩ := param_insertion hs hc ins cm w hw line
  have d : P.dim = n := by
    apply P.dim_eq_of_char
    apply smul_left_injective ℂ hw
    beta_reduce
    rw [← hP, LinearMap.sum_apply]
    simp [Nat.cast_smul_eq_nsmul]
  refine ⟨P,d,?_⟩
  filter_upwards [card,he] with v hv he f hf
  apply Multiset.eq_of_powerSum_eq
  · rw [Param.card_roots,d,hv]
  rw [Param.card_roots,d]
  intro a ha ha'
  rw [Param.powerSum_roots]
  apply smul_left_injective ℂ hw
  beta_reduce
  rw [← hP, LinearMap.sum_apply]
  simpa using he f hf a ⟨by omega,by omega⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
