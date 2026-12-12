module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.DetectionBase
import OAI.NumberTheory.Transcendence.Exponential.ME.Wronskian

/-!
# Mixed-weight order bound at full level by Wronskian
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

open Exponential.ME.Modular Module

local notation "Z" => UpperHalfPlane.coe

variable {d : ℕ} {f : ℍ → ℂ}

private def logMap (d : ℕ) : (Fin (d+1) → mixed 1 d) →ₗ[ℂ] (ℍ → ℂ) :=
  LinearMap.lsum ℂ _ ℂ fun i =>
    LinearMap.mulLeft _ (Z^i.val) ∘ₗ (mixed 1 d).subtype

private theorem logMap_gen (hf : f ∈ mixed 1 d) {i : ℕ} (hi : i ≤ d) :
    Z^i * f ∈ (logMap d).range := by
  refine ⟨Pi.single (⟨i, by omega⟩ : Fin (d+1)) ⟨_,hf⟩, ?_⟩
  rw [logMap, LinearMap.lsum_piSingle]
  rfl

private theorem log_mixed (hf : f ∈ mixed 1 d) {n : ℕ} (h : ∀ i : ℕ, i < n → Q i f = 0) :
    LogQ n f := by
  have hh := (mixed_width hf).hasQ
  simp only [Nat.cast_one, div_one] at hh
  obtain ⟨g,e,a,c⟩ := hh.disk one_pos
  exact .base (g := g) ⟨fun hx => a _ (mem_ball_zero_iff.mpr hx), e⟩
    ((natCast_le_analyticOrderAt_iff_coeff_taylorSeries (a 0 (by simp)) n).mpr
      (fun i hi => (c i).trans (h i hi)))

private theorem log_logMap (hf : f ∈ (logMap d).range) : LogQ 0 f := by
  obtain ⟨x,rfl⟩ := hf
  rw [logMap, LinearMap.lsum_apply, LinearMap.sum_apply]
  change Vanish none 0 _
  refine .sum _ _ fun i => ?_
  exact LogQ.mul'
    (zero_mul i.val ▸ (Vanish.pow (v := none) (n := 0) LogQ.coe i.val))
    (log_mixed (x i).property (by omega))

private def J (γ : SL(2,ℤ)) : ℍ → ℂ := fun z => denom γ z

private theorem denom_gen (γ : SL(2,ℤ)) (hf : f ∈ mixed 1 d) (m p : ℕ) (h : m+p ≤ d) :
    J γ ^ m * Z ^ p * f ∈ (logMap d).range := by
  induction m generalizing p with
  | zero => simpa using logMap_gen hf (show p ≤ d by omega)
  | succ m ih =>
    have a := Submodule.smul_mem _ (γ 1 0 : ℂ) (ih (p+1) (by omega))
    have b := Submodule.smul_mem _ (γ 1 1 : ℂ) (ih p (by omega))
    convert Submodule.add_mem _ a b using 1
    ext z
    simp [J, denom]; ring

private theorem orbit_gen (γ : SL(2,ℤ)) (hf : f ∈ mixed 1 d) :
    f ∣[(0:ℤ)] γ ∈ (logMap d).range := by
  induction hf using mixed_induction with
  | add _ _ _ _ a b => rw [SlashAction.add_slash]; exact Submodule.add_mem _ a b
  | gen k i h f hf =>
    let c : ℂ := anomaly * γ 1 0
    let B := J γ ^ 2 * E2 + c • J γ
    have aux (n m p : ℕ) (h1 : m+2*n ≤ d) (h2 : k+2*(p+n) ≤ d) :
        B^n * J γ^m * (E2^p * f) ∈ (logMap d).range := by
      induction n generalizing m p with
      | zero =>
        simpa using denom_gen γ (mixed_gen hf (by simpa using h2)) m 0 (by omega)
      | succ n ih =>
        have a := ih (m+2) (p+1) (by omega) (by omega)
        have b := Submodule.smul_mem _ c (ih (m+1) p (by omega) (by omega))
        convert Submodule.add_mem _ a b using 1
        ext z
        simp [B]; ring
    convert aux i k 0 h (by omega) using 1
    ext z
    rw [SL_slash_apply, Pi.mul_apply, Pi.pow_apply, E2_smul γ, pure_cov hf γ (mem_Gamma_one γ)]
    simp [B,c,J]
    ring

private def orbitBound (d : ℕ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | ∀ γ : SL(2,ℤ), f ∣[(0:ℤ)] γ ∈ (logMap d).range}
  zero_mem' γ := by rw [SlashAction.zero_slash]; exact Submodule.zero_mem _
  add_mem' a b γ := by rw [SlashAction.add_slash]; exact Submodule.add_mem _ (a γ) (b γ)
  smul_mem' t _ a γ := by rw [SL_smul_slash]; exact Submodule.smul_mem _ t (a γ)

private theorem numeric (r n : ℕ)
    (h : 12 * (1 * (n-r)) ≤ (12 * wrWeight 0 r).toNat / 12) :
    n ≤ r^2 := by
  rw [wrWeight_eq, zero_add] at h
  cases r with
  | zero => norm_num at h; omega
  | succ r =>
    rw [Nat.cast_succ, add_sub_cancel_right, ← Nat.cast_succ, ← Nat.cast_mul,
      show (12:ℤ) = (↑(12:ℕ)) by rfl, ← Nat.cast_mul, Int.toNat_natCast] at h
    rw [sq, add_mul, one_mul]
    change n ≤ r * r.succ + r.succ
    omega

/-- Full level mixed-weight zero estimate. -/
theorem mixed_sturm_one :
    ∃ C : ℕ, ∀ (d : ℕ) f, f ∈ mixed 1 d →
      (∀ i : ℕ, i ≤ C * (d+1)^8 → Q i f = 0) → f = 0 := by
  obtain ⟨C,hC⟩ := dim_mixed 1
  refine ⟨C^2, fun d f hf h => ?_⟩
  by_contra hne
  have le : orbitBound d ≤ (logMap d).range := by
    intro g hg
    simpa only [SlashAction.slash_one] using hg 1
  have := Submodule.finiteDimensional_of_le le
  obtain ⟨F,hF,e⟩ := exists_automorphic_wronskian 0 (orbitBound d)
    (fun _ hg => log_logMap (le hg))
    (fun g hg γ δ => by rw [← SlashAction.slash_mul]; exact hg _)
  have hv := e none (C^2 * (d+1)^8 + 1) 1
    (fun _ => ⟨f, fun γ => orbit_gen γ hf⟩)
    (linearIndependent_unique_iff.mpr fun he => hne (congrArg Subtype.val he))
    (fun _ => log_mixed hf (fun i hi => h i (by omega)))
  have lo := numeric _ _ (order_le F hF hv)
  have hi := (Submodule.finrank_mono le).trans (logMap d).finrank_range_le
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hi
  have hboth := lo.trans (Nat.pow_le_pow_left (hi.trans (Nat.mul_le_mul_left _ (hC d))) 2)
  rw [show ((d+1)*(C*(d+1)^3))^2 = C^2 * (d+1)^8 by ring] at hboth
  omega

end Classicality
end OAI.NumberTheory.Transcendence.Modularity
