module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Sweep
public import OAI.NumberTheory.Langlands.WeightMonodromy.Realize

/-! Chip cost estimate needed at adapted sweeps; discharged in Cost/. -/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open EN
open scoped Ac
set_option autoImplicit false

open WeightMonodromy.MT WeightMonodromy.WChip Filter

variable [Env] (p : ℕ) [Fact p.Prime]

structure ChipBound (w : Sweep) (η : ℝ) (N : ℕ) (δ : ℝ) : Prop where
  precision : η * Real.exp (-w.t) ≤ Real.log p
  bound {B : Bank} [B.Radial] {i : ℕ} (hi : i < w.span)
    (D : WChip B.geo p .base (w.t + i * Real.log p))
    (h : ℝ) (hh : h ∈ Set.Icc 0 η) :
    D.actAt (Z p w.m) h (post p) = 0 ∧
    (h - δ * η) * (w.m * Real.log p) ≤ mass (D.act (Z p w.m) ((p * mu p)^N)) h

def CostLaw : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, ∀ᶠ m in atTop, ∀ (w : Sweep) (η : ℝ),
    w.m = m → w.adapted H η → ChipBound p w η N (C * rate w.J w.m)

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
