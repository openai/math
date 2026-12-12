module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.GridEff
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.ProbeData
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.FlagEff
public import OAI.NumberTheory.Transcendence.Eff.SpanSemi

/-! # Verification and cost algorithms for Betti probes -/

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate MumfordTate.M Matrix Curves Curves.Kernel

variable [ESABase]

@[local effect] lemma goodGrid :
    Can (EDIMS U F T, INPUT (B : L.Base) (P : Probe B U F T) (R : ℕ),
      getE (P.GoodGrid R)) := by
  unfold Probe.GoodGrid Probe.monQ
  eff

@[local effect] lemma boundsGrid :
    Can (EDIMS U F T, INPUT (B : L.Base) (P : Probe B U F T) (R A : ℕ),
      getE (P.BoundsGrid R A)) := by
  unfold Probe.BoundsGrid
  eff

public theorem ProbeEff.assemblyStep [CarrierClaim] : ProbeEff where
  valid := by
    eff_intro' U F T B P hm
    eff_obtain R hR := find_jetGeometry B
    · eff
    eff_semi_via
      P.GoodGrid R ∧
      fpart P.η ≠ 0 ∧
      Submodule.span ℚ
        (Set.range (fun γ => readVec ((P.monQ γ).val *ᵥ P.ηQ))) = ⊤
    · unfold Probe.monQ Probe.ηQ
      eff [Vector.semi_span_range_top]
    · rw [← Probe.good_iff hR hm]
      exact ⟨fun ⟨g,n,s⟩ => ⟨g,n,s⟩, fun ⟨g,n,s⟩ => ⟨g,n,s⟩⟩
  bounds := by
    eff_intro' U F T B P hm h
    eff_obtain R hR := find_jetGeometry B
    · eff
    eff_obtain A hA : FIND A, P.BoundsGrid R A
    · eff_search
      · exact P.exists_boundsGrid R
      · eff
      · eff
    eff_use A^2
    · eff
    · exact Probe.complexity_of_grid hR hm hA h

end OAI.NumberTheory.Transcendence.Effective
