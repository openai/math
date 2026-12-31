module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Incidence
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Escape

/-! The compact incidence relation. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Set

variable {G : Ground}

/-- Joint fixed pairs. -/
def joint (s : Set G.Z) (k : Set G.Pt) : Set (G.Z × G.Pt) :=
  s ×ˢ k ∩ {p | p.1 • p.2 = p.2}

variable [G.Places] [G.OrbitRules]

theorem compact_joint {s : Set G.Z} {k : Set G.Pt} (hs : IsCompact s) (hk : IsCompact k) :
    IsCompact (joint s k) := by
  let : ContinuousSMul G.Z G.Pt := OrbitRules.continuous
  let : T2Space G.Pt := OrbitRules.t2
  exact (hs.prod hk).inter_right (isClosed_eq (continuous_fst.smul continuous_snd) continuous_snd)

theorem compact_incidence [G.Shrinking] {s : Set G.Z} (hs : IsCompact s) (out : 1 ∉ s) :
    IsCompact (G.incidence 1 1 s) := by
  obtain ⟨K, hK, k⟩ := exists_compact_incidence hs out
  have e : G.incidence 1 1 s = Prod.snd '' joint s K := by
    ext χ
    rw [mem_incidence_one]
    constructor
    · exact fun ⟨z, hz, fix⟩ => ⟨(z, χ), ⟨⟨hz, k χ z hz fix⟩, fix⟩, rfl⟩
    · rintro ⟨_, ⟨⟨hz, _⟩, fix⟩, rfl⟩
      exact ⟨_, hz, fix⟩
  rw [e]
  exact (compact_joint hs hK).image continuous_snd

theorem closed_placements (x y : G.Z) (χ : G.Pt) :
    IsClosed {z : G.Z | z • (y • χ) = x • χ} := by
  let : ContinuousSMul G.Z G.Pt := OrbitRules.continuous
  let : T2Space G.Pt := OrbitRules.t2
  exact isClosed_eq (continuous_id.smul continuous_const) continuous_const

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
