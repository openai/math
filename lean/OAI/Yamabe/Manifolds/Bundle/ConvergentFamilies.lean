module

public import OAI.Yamabe.Manifolds.Bundle.ConfigFamilies
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
import OAI.Yamabe.Manifolds.Bundle.LeafwiseConfigs

namespace OAI

/-! ConfigConverges in family notation -/

public section

set_option autoImplicit false

namespace Yamabe.Manifolds.Bundle

open Monopole Filter Set Topology

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]

variable {I : Type} {l : Filter I} {n m : ℕ∞}
variable {B C : Bundle X SpinGaugeGroup} {s t : Set X} {x : X}
variable {z z' : I → Configuration X} {z₀ z₀' : Configuration X}
variable {g g' : I → X → SpinGaugeGroup} {g₀ g₀' : X → SpinGaugeGroup}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem configConvergesOn_iff_configFamilyWithin :
    B.ConfigConvergesOn l n z z₀ s ↔
      ∀ x ∈ s, B.ConfigFamilyWithin n (FilterLimit.extend z z₀) s (.limitPoint : FilterLimit l) x := by
  simp_rw [configFamilyWithin_param_iff_smoothConfigWithin]
  rfl

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem configConverges_iff_configFamilyAt :
    B.ConfigConverges l n z z₀ ↔
      ∀ x, B.ConfigFamilyAt n (FilterLimit.extend z z₀) (.limitPoint : FilterLimit l) x := by
  rw [ConfigConverges, configConvergesOn_iff_configFamilyWithin]
  exact ⟨fun h x => h x trivial, fun h x _ => h x⟩

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem ConfigConvergesOn.configFamilyWithin (h : B.ConfigConvergesOn l n z z₀ s) (hx : x ∈ s) :
    B.ConfigFamilyWithin n (FilterLimit.extend z z₀) s (.limitPoint : FilterLimit l) x :=
  configConvergesOn_iff_configFamilyWithin.mp h x hx

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem ConfigConverges.configFamilyAt (h : B.ConfigConverges l n z z₀) (x : X) :
    B.ConfigFamilyAt n (FilterLimit.extend z z₀) (.limitPoint : FilterLimit l) x :=
  configConverges_iff_configFamilyAt.mp h x

end Yamabe.Manifolds.Bundle

end
end OAI
