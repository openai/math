module

public import OAI.Yamabe.TorusCap.WallGuard
public import OAI.Yamabe.TorusCap.Chambers.Wall
public import OAI.Yamabe.TorusCap.FlagSide
public import OAI.Yamabe.TorusCap.ComplexAdjoint.CubicData
public import OAI.Yamabe.TorusCap.LowModes.LowRepresentation
public import OAI.Yamabe.TorusCap.LowModes.Action
public import OAI.Yamabe.Degree.ComplexDegree
public import OAI.Yamabe.TorusCap.LowModePolarization
public import OAI.Yamabe.Gauge.ActionOperations
import OAI.Yamabe.TorusCap.CharacterProduct.ResonantWall

/-!
The signed exterior degrees satisfy the weight-string relation at each rank-one matter
wall.
-/

namespace OAI

public section

namespace Yamabe.TorusCap
open Yamabe.Degree Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff

variable {G H X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ} {A : Set X}
open Yamabe.Monopole Chambers

variable {jg : ComplexStructure (Lie G)} {jh : ComplexStructure (Lie H)} {jx : ComplexStructure X} {jy : ComplexStructure Y}
variable {u : Wall} {πb : G →G CentralizerGroup u.t.roots} {inc : H →G G} {τ : H →G CentralizerGroup ∅}

/-- Assume compact control on the nonnegative-cubic solutions
of the weak problem downstairs. Then we get an all-but-one vanishing
rule for signed slot degrees; and they form an arithmetic progression
in the special case.

Here `G` is the gauge group downstairs, with `πb` its boundary map,
and `H` the smaller group upstairs (with flag), with boundary map `τ`.
`z` gives the whole transverse gauge soft mode; `w`, the matter soft mode.
The equation `f` is the common weak problem; at slot `k` we add
equations killing particular soft coordinates (`wLow`, `zLow`).
All counts are in the designated part `A`. -/
theorem matterWall
    (side : FlagSide πb inc τ)
    (glob : FredholmEquation a b f i)
    (z : X → ComplexAdjoint) (w : X → Spinor)
    (zs : ContDiff ℝ ∞ z) (ws : ContDiff ℝ ∞ w)
    (zm : ∀ x, z x ∈ LowModes.transverseSpace u.t)
    (wm : ∀ x, w x ∈ LowModes.spinorSpace u.t)
    (ze : ∀ g x, z (a.act g x) = ComplexAdjoint.gauge (πb g).val (z x))
    (we : ∀ g x, w (a.act g x) = Spinor.gauge (πb g).val (w x))
    (hd : WallGuard a {x | f x = 0 ∧ 0 ≤ lowModeCubic (z x) (w x)} A)
    (hs : EssentiallyComplexSymbol a f jg jx jy)
    (hi : ∀ ξ, inc.dLie (jh ξ) = jg (inc.dLie ξ))
    (hb : ∀ ξ, πb.dLie (jg ξ) = centralizerStructure u.t.roots (πb.dLie ξ)) :
    WallLaw u (fun k =>
      let c := u.sector k
      let h := fun x => (f x, LowModes.wLow c u.t (w x), LowModes.zLow u.t (z x))
      let r := (LowModes.lowSpinorRepresentation c u.t).prod (LowModes.lowTransverseRepresentation u.t)
      complexDegree (a.pull inc) ((b.pull inc).prod (r.pull τ)) h (zeros h A)
        jh jx (jy.prod ((discardedSpinorStructure c u.t).prod (discardedRootStructure u.t)))) :=
  CharacterProduct.matter side glob z w zs ws zm wm ze we hd hs hi hb

end Yamabe.TorusCap

end

end OAI
