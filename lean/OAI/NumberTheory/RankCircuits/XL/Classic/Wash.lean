module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Sheet
public import OAI.NumberTheory.RankCircuits.XL.Auto.Hecke
import OAI.NumberTheory.RankCircuits.XL.Auto.SectHecke
import OAI.NumberTheory.RankCircuits.XL.Auto.Strong

/-! Hecke kills boundary after split-prime subtraction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

variable {f : Music} {N : ℕ} {q : Primes}

theorem cusp_of_lim_K (h : ∀ k : KA, Tone.lim (f (ig k)) = 0) : Cusp f := by
  intro g
  obtain ⟨a,k,rfl⟩ := factor_irat_ig g
  rw [Sect.equiv]
  apply Tone.Cusp.move
  rw [Tone.cusp_iff]
  intro γ
  rw [← Tone.val_inv_sgQ, Tone.zeroAt_iff, ← Sect.equiv, map_inv, irat_sgQ,
    ← map_inv, ← map_mul]
  exact h _

open Hecke

private theorem lim_alpha (q : Primes) (i : ℕ) (t : Tone) :
    Tone.lim (stepA q i • t) = Tone.lim t / q := by
  have h := Tone.lim_tri (stepA q i) (by simp [stepA, QG.primeA]) (stepA q i • t)
  rw [inv_smul_smul] at h
  simp [stepA, QG.primeA] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr q.prop.ne_zero)).mpr h.symm

private theorem lim_beta (q : Primes) (t : Tone) :
    Tone.lim (QG.primeD q • t) = Tone.lim t * q := by
  have h := Tone.lim_tri (QG.primeD q) rfl (QG.primeD q • t)
  simp [QG.primeD] at h
  exact ((eq_div_iff (Nat.cast_ne_zero.mpr q.prop.ne_zero)).mp h).symm

theorem wash_full (hf : Fixed (Level.full N) f) (h : q.val ≡ 1 [MOD N]) :
    Cusp (Hec q f - ((q : ℂ)+1) • f) := by
  apply cusp_of_lim_K
  intro k
  rw [Sect.sub_apply, Sect.smul_apply, map_sub, map_smul, smul_eq_mul, Sect.Hec_congr hf h,
    Fintype.sum_option, map_add, map_sum]
  simp only [step, lim_beta, lim_alpha,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.prop.ne_zero)]
  ring

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
