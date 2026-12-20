module

public import OAI.NumberTheory.ShaAV.Seed.Stages
public import OAI.NumberTheory.ShaAV.Seed.SecBasic

/-!
# Paying in full for disk precision

The ordinary request's reduction frequency is very high, but we have
headroom in the height budget to scale all generators at the marked prime.
This is why ordinary requests don't intrinsically need the large-period (hardness) condition.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real

variable [NNData] {X : AV} {u : ParamV} {K : Amb} {p : Nat.Primes} {ι : Type} {m : ℕ} {C : ℝ}

lemma span_paid
    (z : Pad p → ι → X)
    (hs : X.sec 1 (ell u) ≤ Submodule.span ℂ
      {f | X.SmallSec 1 (ell u) X.act K (C * ell u) f})
    (hc : C ≤ u.Y) (he : X.e ≤ u.Y)
    (hp : log p.val ≤ 2 * u.P) (hm : m ≤ ell u) :
    X.sec 1 (ell u) ≤ Submodule.span ℂ (family u K m z u.P) := by
  have hpn := p.prop.pos
  let c : ℂ := (p.val : ℂ) ^ (m * X.e)
  have cn : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpn.ne')
  let cost := ((m * X.e : ℕ) : ℝ) * log p.val
  have hv (w : World) : w.v c ≤ exp (winf cost w) := by
    dsimp [c]
    rw [map_pow]
    cases w with
    | inf =>
      rw [World.inf_nat]
      change _ ≤ exp cost
      dsimp [cost]
      rw [exp_nat_mul, exp_log (by positivity)]
    | fin =>
      change _ ≤ exp 0
      rw [exp_zero]
      exact pow_le_one₀ (by mist) (by mist)
  refine hs.trans (Submodule.span_le.mpr fun f hf => ?_)
  change X.SmallSec _ _ _ _ _ _ at hf
  rw [← inv_smul_smul₀ cn f]
  apply Submodule.smul_mem
  refine Submodule.subset_span ⟨(hf.smul (pow_mem (natCast_mem _ _) _) hv).mono ?_, ?_⟩
  · money only [hc, he, hp, hm]
  · intro e _ x _
    rw [X.fee_smul]
    have t : (World.fin e).v c = (p.val : ℝ)⁻¹ ^ (m * X.e) := by
      dsimp [c]
      rw [map_pow, World.v_p]
    rw [t]
    exact mul_le_of_le_one_right (by positivity) (hf.fin _ _)

end SAV.Approx
