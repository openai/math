module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowScores

/-! # Orbit assumptions for recovery -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Compact-place points with their disjoint union topology. -/
class Ground.Top (G : Ground) : Prop where
  nonempty : Nonempty G.Pt
  haus : T2Space G.Pt
  secondPt : SecondCountableTopology G.Pt
  cont : ContinuousSMul G.Z G.Pt
  open_orbit (p : G.Pt) : IsOpen (MulAction.orbit G.Z p)
  compact_orbit (p : G.Pt) : IsCompact (MulAction.orbit G.Z p)

namespace Ground

attribute [instance] Top.nonempty Top.haus Top.cont Top.secondPt
export Top (open_orbit compact_orbit)

instance (G : Ground) [G.Top] : WeaklyLocallyCompactSpace G.Pt :=
  ⟨fun p => ⟨_, G.compact_orbit p, (G.open_orbit p).mem_nhds (MulAction.mem_orbit_self p)⟩⟩

end Ground

/-- Additional assumptions on nongeneric points. -/
class Arena.Top {G} (A : Arena G) : Prop where
  haus : T2Space A.Pt
  continuous_inc : Continuous A.inc
  inc_injective : Function.Injective A.inc
  inc_smul (z : G.Z) (p) : A.inc (z • p) = z • A.inc p
  escapes {p} : A.Wandering p → ∀ C : Set A.Pt, IsCompact C → ∃ z : G.Z, z • p ∉ C

namespace Arena

attribute [instance] Top.haus
export Top (continuous_inc inc_injective inc_smul escapes)

instance {G : Ground} [G.Top] {A : Arena G} : Nonempty A.Pt :=
  Nonempty.map A.inc inferInstance
