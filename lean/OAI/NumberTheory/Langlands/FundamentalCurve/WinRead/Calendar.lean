module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadSeam
public import Mathlib.Topology.Compactness.Compact

/-!
# Local length laws

Common format for pointwise results about window lengths and tangent
residue. See also `WinRead.Tangent` (characterization) and
`TangentBasic` (consequences).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open Filter Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
variable {Ω : Type} [TopologicalSpace Ω]

/-- Lengths of pointwise windows. `p z d` is the reading of a window
at location z and duration d. `r z` is residue at z, projecting to H.

Trial values are continuous (including markers and inputs).
Unmarked trials (plain PP terms), normalized by duration, limit to
residue trial value at short durations, generic trial value at long
durations. Convergence uniform on compacts in the address.
-/
structure Calendar (p : Ω → ℝ → WinRead S)
    (H : S.Sub) (r : Ω → ∀ {X}, S.pred X → S.pred X) : Prop where
  lines (z) : Lines (p z)
  tangent (z) : Tangent (p z) H (r z)
  continuous_val {X} {V : C → Type} {I : Type} (t : PPTrial V I X) :
    Continuous fun z : Ω × ℝ × (∀ Y, V Y → S.pred Y) × (I → ℝ) =>
      (p z.1 z.2.1).val t (fun i => z.2.2.1 _ i) z.2.2.2
  continuous_residue (X) : Continuous fun z : Ω × S.pred X => r z.1 z.2
  matching {K : Set Ω} (hK : IsCompact K) {X} (x : S.pred X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] 0, ∀ z ∈ K,
      dist ((p z d).sp x) ((p z d).sp (r z x)) ≤ d * ε
  short {K : Set Ω} (hK : IsCompact K) {X} {V : C → Type}
      (t : PPTerm V X) (x : ∀ {Y}, V Y → S.pred Y) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] 0, ∀ z ∈ K,
      |rk (t.eval (fun i => (p z d).sp (x i))) / d -
        rk (t.eval (fun i => r z (x i)))| ≤ ε
  long {K : Set Ω} (hK : IsCompact K) {X} {V : C → Type}
      (t : PPTerm V X) (x : ∀ {Y}, V Y → S.pred Y) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ z ∈ K,
      |rk (t.eval (fun i => (p z d).sp (x i))) / d - rk (t.eval x)| ≤ ε

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
