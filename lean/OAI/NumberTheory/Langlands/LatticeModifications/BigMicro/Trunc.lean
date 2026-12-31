module

public import OAI.NumberTheory.Langlands.LatticeModifications.Faster

/-!
# The truncation schedule
-/

public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter

lemma BigMicro.trunc {I : Type*} {U : UFrame I} {m : I → Micro}
    (h : BigMicro U m) : Tendsto (fun i => (m i).trunc) U.f atTop := by
  have ha : Tendsto (fun i => ⌊log (log (m i).lg)⌋₊) U.f atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp h.lg))
  exact tendsto_atTop_mono (fun _ => Nat.le_succ _) ha

end OAI.NumberTheory.Langlands.LatticeModifications
