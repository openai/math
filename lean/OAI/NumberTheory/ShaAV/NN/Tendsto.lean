module
public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.NN.Growth

/-!
# Hilbert function asymptotics
-/

public section
set_option autoImplicit false

namespace SAV.AV

open Filter
open scoped Topology

variable [NNData] [NNTheory] (X : AV)

/-- Shifted Hilbert asymptotics. -/
theorem tendsto_hilbert_shift (a b : ℕ) :
    Tendsto (fun n : ℕ =>
        (Module.finrank ℂ (X.forms (n + a)) : ℝ) / (↑(n + b) : ℝ) ^ X.g)
      atTop (𝓝 ((X.e : ℝ) / X.g.factorial)) :=
  NN.tendsto_of_choose_bounds (fun n => Module.finrank ℂ (X.forms n)) X.e X.g X.jetSlack
    X.hilbert_lower X.hilbert_upper a b

/-- Hilbert asymptotics. -/
theorem tendsto_hilbert :
    Tendsto (fun n : ℕ => (Module.finrank ℂ (X.forms n) : ℝ) / (n : ℝ) ^ X.g)
      atTop (𝓝 ((X.e : ℝ) / X.g.factorial)) :=
  X.tendsto_hilbert_shift 0 0

end SAV.AV
