module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BroadcastCoverage
public import OAI.NumberTheory.Langlands.LatticeModifications.FlowsInto.Influx

/-!
# Flowing census broadcasts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Wall

theorem relay [HaveLocale] {r : Reservoir} {c : Census} (f : FlowsInto r c) :
    Accepted c r := by
  intro F _ _ S p l g D k hk
  refine ⟨_, f.accept hk, ?_⟩
  let := (l.setting Unit).action
  intro s hs h e
  symm
  refine l.trace_amount Unit s hs h fun d => ?_
  rw [e]
  have a : l.ballot Unit d ∈ (l.setting Unit).plaques.extend s ↔ d ∈ s :=
    Set.ext_iff.mp ((l.setting Unit).plaques.diagram_preimage_extend hs) d
  classical
  exact if_congr a rfl rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
