module

public import OAI.NumberTheory.ShaAV.Seed.Origins
public import OAI.NumberTheory.ShaAV.Seed.Roots
public import OAI.NumberTheory.ShaAV.Seed.End
import OAI.NumberTheory.ShaAV.Twist.Bounds


public section

namespace SAV

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Approx

theorem approximation [NNData] [Pads] [MetricKit] [TorusKit]
    [Auxiliary.Theory] [Volume.Theory]
    [Mark.Target] [Inner.MajorityKit] [Span.API] : Approximation where
  requests X _ _ _ := by
    have hg : 0 < X.g := X.g_pos_iff.mpr AV.Simple.nontrivial
    -- This part in fact needs no extra fixed extension.
    refine ⟨⊥, inferInstance, fun F _ _ d => ?_⟩
    obtain ⟨S₀, h⟩ := safe X
    refine ⟨S₀, fun S hS => ?_⟩
    have hs := h S hS
    have hi (q) (hq : q ∉ S) := X.inertiaGood d (hs q hq).1
    filter_upwards [origins d S hs hi, divide d S hs hi, roots hg d S, make hg d S hs]
      with u origin div root finish
    exact finish origin div root

end SAV
