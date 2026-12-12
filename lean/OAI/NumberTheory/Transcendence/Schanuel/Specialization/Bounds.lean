module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Realization
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Scale
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Basic

/-!
# Growth of the digit depth

The depth `reserve k` is the ceiling of `k * (log k) ^ (1 / 4)`. It eventually exceeds every
fixed multiple of `k`, and its ratio to `k * √(log k)` tends to zero. Both bounds hold along
the selected scales, independently of the degree cutoff.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration Filter Topology

def reserve (k : ℝ) : ℕ :=
  ⌈k * √√(Real.log k)⌉₊

private lemma tendsto_cushion :
    Tendsto (fun k => √√(Real.log k)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)

lemma deep (c : ℝ) : ∀ᶠ k in atTop, c * k ≤ reserve k := by
  filter_upwards [eventually_ge_atTop 0, tendsto_cushion.eventually (eventually_ge_atTop c)]
    with k hk h
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h hk).trans (Nat.le_ceil _)

lemma shallow :
    Tendsto (fun k : ℝ => (reserve k : ℝ) / (k * √(Real.log k))) atTop (𝓝 0) := by
  have hc : Tendsto (fun k => k * √√(Real.log k)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ tendsto_cushion
  refine ((tendsto_nat_ceil_div_atTop.comp hc).div_atTop tendsto_cushion).congr ?_
  intro k
  rw [Function.comp_apply, div_div, mul_assoc, ← sq,
    Real.sq_sqrt (Real.sqrt_nonneg _)]
  rfl

variable {p : Plan} (f : SelectedScales p) (A : f.I → p.P → StateSpace) (v : p.P)

abbrev mantle : DigitScale f.I where
  toScaledFamily := (f.venue A).batch v
  K := ramp f
  two_le _ := p.two_le_K _
  weight_eq _ := rfl
  N i := reserve ((ramp f).height i)
  deep c := f.K_grows.eventually (deep c)

lemma mantle_shallow :
    let M := mantle f A v
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) :=
  shallow.comp f.K_grows

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
