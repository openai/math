module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Plant
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Forge
public import OAI.NumberTheory.EllipticRank.FQ.Finish

/-!
# Delivery is colored
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.FQ

open OAI.NumberTheory.RankCircuits NSA Growth HX Forge
set_option synthInstance.maxSize 4096

theorem colored (z : Input) : (delivery.gives z).toPlant.Colored := by
  intro p hp I _ τ h
  refine ⟨colors τ, ?_, ?_⟩
  · intro a U i
    exact gate_dim (part τ {i}) hp _ (by standardize with h; exact h i) U
  · intro s a x r hx m e
    exact pick_mute (part τ s) p hx (by
      standardize with e
      exact fun i k => e i k.2)

end OAI.NumberTheory.EllipticRank.FQ
