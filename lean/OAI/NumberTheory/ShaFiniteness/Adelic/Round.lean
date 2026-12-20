module

public import OAI.NumberTheory.ShaFiniteness.Adelic.Modulus
public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.RankCircuits.Place.Complete
import OAI.NumberTheory.RankCircuits.Place.Weak

/-!
# Scaling to a real-valued budget

Real budgets at finitely many exceptional primes are rounded to powers
of the rational primes; this has an explicit total cost.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open Filter
namespace OAI.NumberTheory.ShaFiniteness

open Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Dominate a real-valued adelic budget by a divisor, at the cost of a
logarithm for each prime at which rounding might be needed. -/
theorem exists_budget_divisor (f : Place K → ℝ)
    (hf : ∀ᶠ v in cofinite, f v = 0)
    (hc : ∀ v w : Place K, v.abs = w.abs → f v = f w)
    (S : Finset Nat.Primes)
    (hr : ∀ p ∉ S, ∀ e : FinEmb K p, ∃ x : K, ‖e x‖ = exp (f (.fin ⟨p,e⟩))) :
    ∃ D : Divisor K, (∀ v, f v ≤ D v) ∧ D.deg ≤ psum f + ∑ p ∈ S, log p.val := by
  let R (p : Nat.Primes) (t : ℝ) : ℝ :=
    if p ∈ S then (⌈t / log p.val⌉ : ℤ) * log p.val else t
  let g : Place K → ℝ := fun
    | .arch σ => f (.arch σ)
    | .fin ⟨p,e⟩ => R p (f (.fin ⟨p,e⟩))
  have hp (p : Nat.Primes) : 0 < log p.val := log_pos (by exact_mod_cast p.property.one_lt)
  have hg : ∀ᶠ v in cofinite, g v = 0 := by
    filter_upwards [hf] with v hv
    rcases v with σ|⟨p,e⟩
    · exact hv
    · simp [g,R,hv]
  have hgc : ∀ {v w : Place K}, v.abs = w.abs → g v = g w := by
    rintro (σ|⟨p,e⟩) (τ|⟨q,d⟩) h
    · exact hc _ _ h
    · exact (arch_fin_ne _ _ h).elim
    · exact (arch_fin_ne _ _ h.symm).elim
    · have he : p = q := FinPlace.prime_eq (v := ⟨p,e⟩) (w := ⟨q,d⟩) (by
        rw [show FinPlace.av ⟨p,e⟩ = FinPlace.av ⟨q,d⟩ from h]; exact fun _ _ => Iff.rfl)
      subst q
      exact congrArg (R p) (hc _ _ h)
  have hgr : ∀ v : FinPlace K, ∃ x : K, ‖v.2 x‖ = exp (g (.fin v)) := by
    rintro ⟨p,e⟩
    by_cases h : p ∈ S
    · let z := ⌈f (.fin ⟨p,e⟩) / log p.val⌉
      refine ⟨(p.val : K)⁻¹ ^ z, ?_⟩
      simp only [g,R,ite_eq_left h]
      rw [map_zpow₀, map_inv₀, map_natCast, norm_zpow, norm_inv, cp_norm_p, inv_inv,
        ← log_zpow, exp_log (zpow_pos (Nat.cast_pos.mpr p.property.pos) _)]
    · simpa only [g,R,ite_eq_right h] using hr p h e
  refine ⟨⟨g,hg,hgc,hgr⟩, ?_, ?_⟩
  · rintro (σ|⟨p,e⟩)
    · exact le_rfl
    · simp only [g,R]
      split
      · exact (div_le_iff₀ (hp p)).mp (Int.le_ceil _)
      · exact le_rfl
  · let M := modulus K S (fun _ => 1)
    have he : psum M = ∑ p ∈ S, log p.val := by
      simp [← deg_def, M, modulus_deg]
    rw [← he, ← psum_add hf M.cofinite]
    apply psum_mono hg
    · filter_upwards [hf,M.cofinite] with v hv hv'
      simp [hv,hv']
    rintro (σ|⟨p,e⟩)
    · simp [g,M,modulus_arch]
    · simp [g,R,M,modulus_fin]
      split
      · have h := mul_le_mul_of_nonneg_right
          (Int.ceil_lt_add_one (f (.fin ⟨p,e⟩) / log p.val)).le (hp p).le
        rw [add_mul, div_mul_cancel₀ _ (hp p).ne', one_mul] at h
        exact h
      · simp

/-- Scale so an adelic quantity bounded above by `exp (f v)` becomes at
most one at finite places, and bounded according to total cost at infinity. -/
theorem exists_budget_scaling (f : Place K → ℝ)
    (hf : ∀ᶠ v in cofinite, f v = 0)
    (hc : ∀ v w : Place K, v.abs = w.abs → f v = f w)
    (S : Finset Nat.Primes)
    (hr : ∀ p ∉ S, ∀ e : FinEmb K p, ∃ x : K, ‖e x‖ = exp (f (.fin ⟨p,e⟩))) :
    ∃ x : K, x ≠ 0 ∧
      (∀ p (e : FinEmb K p), ‖e x‖ * exp (f (.fin ⟨p,e⟩)) ≤ 1) ∧
      ∀ σ : Arch K, ‖σ x‖ * exp (f (.arch σ)) ≤
        exp (adelicCost K + psum f + ∑ p ∈ S, log p.val) := by
  obtain ⟨D,hD,hdeg⟩ := exists_budget_divisor f hf hc S hr
  let B := arch (K := K) (adelicCost K + psum f + ∑ p ∈ S, log p.val)
  have hDB : adelicCost K ≤ (B - D).deg := by
    rw [deg_sub, show B.deg = adelicCost K + psum f + ∑ p ∈ S, log p.val from deg_arch _]
    linarith
  have := placeAPI
  obtain ⟨x,hx,h⟩ := (B - D).small hDB
  have ht (v : Place K) : v.abs x * exp (f v) ≤ exp (B v) := by
    refine (mul_le_mul (h v) (exp_le_exp.mpr (hD v)) (exp_pos _).le (exp_pos _).le).trans ?_
    rw [← exp_add, Divisor.sub_apply, sub_add_cancel]
  exact ⟨x,hx,fun p e => by simpa [B] using ht (.fin ⟨p,e⟩), fun σ => ht (.arch σ)⟩

end OAI.NumberTheory.ShaFiniteness
