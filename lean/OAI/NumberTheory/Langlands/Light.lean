module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Periscope
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.EvalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalAPI
public import OAI.NumberTheory.Langlands.EN.Clear
import OAI.NumberTheory.Langlands.EN.Solar
public import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Good geometries from a sky

A good sky at a physical rate gives the `Compression.Good` and
`Compression.EvalSetup` instances needed to use compression,
with compatibility of thermals.

This is modulo one lemma block: `LightAPI` says distances at
height zero are preserved at places and evaluations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open EN Lab ArithmeticIntersections LatticeModifications Compression

namespace EN.World

variable {V : Type} (W : World finiteKit V) [GoodWorld W]

def snow : Clear W.gen where
  set _ := {x | W.height x ≤ 0}
  closed := WorldLaw.clear_closed W
  convex := WorldLaw.clear_convex W
  scale r hr x hx := by
    change W.height x ≤ 0 at hx
    change W.height (dilate r x) ≤ 0
    rcases hr.eq_or_lt with h | h
    · rw [← h, zero_dilate, WorldLaw.height_zero]
    rw [WorldLaw.height_hom _ h, le_antisymm hx (WorldLaw.height_nonneg _), mul_zero]
  gate e x hx := by
    change W.height (push _ _) ≤ 0
    rwa [WorldLaw.height_push]
  prod x y hx hy := by
    change W.height (_ ⊗ₑ _) ≤ 0
    rw [WorldLaw.height_tens]
    exact add_nonpos hx hy
  line A t := (WorldLaw.height_anchor W A t).le
  proj x hx := W.splitClosed_clear x hx

end EN.World

variable {R : Arith} (N : Sky finiteKit R) [N.Good]

abbrev ArithmeticIntersections.Sky.snow : Clear N.gen := (N.world Empty.elim).snow

namespace LatticeModifications.Compression

class LightAPI : Prop where
  sun {R : Arith} (N : Sky finiteKit R) [N.Good] (v) : N.snow.Preserved (N.sun v)
  fiber {R : Arith} (N : Sky finiteKit R) [N.Good] {v : R.Place} (ω : v.Eval) :
    N.snow.Preserved (N.fiberSun ω)

structure Bright (N : Sky finiteKit R) (w : ℝ) : Prop where
  pos : 0 < w
  rate : HasRate N.gen w

namespace Bright

variable {N} {w : ℝ}

lemma gen (b : Bright N w) : Good N.gen w := by
  have B : Basic N.gen w := ⟨b.pos,b.rate,inferInstance,inferInstance⟩
  exact ⟨B,_,B,inferInstance,N.snow,.id _,fun _ _ _ _ _ => rfl⟩

private lemma any {H : Geo finiteKit} [Split H] [Control H] (b : Bright N w)
    (f : Solar N.gen H) (h : N.snow.Preserved f) : Good H w :=
  ⟨⟨b.pos,fun A => (f.rate_target A).trans (b.rate A),inferInstance,inferInstance⟩,
    _,b.gen.toBasic,inferInstance,_,_,h⟩

variable [LightAPI] (b : Bright N w)
include b

lemma loc (v) : Good (N.loc v) w :=
  b.any _ (LightAPI.sun N v)

lemma fiber {v : R.Place} (ω : v.Eval) : Good (N.fiber ω) w :=
  b.any _ (LightAPI.fiber N ω)

lemma setup (v : R.Place) : EvalSetup w (N.loc v) v.law N.fiber N.reg N.eval :=
  ⟨N.evalGood v,b.loc v,b.fiber,_,b.gen.toBasic,inferInstance,N.snow,N.sun v,N.fiberSun,
    LightAPI.sun N v,fun ω => LightAPI.fiber N ω,fun _ _ =>
      ⟨Sky.Good.reg_sun ..,fun _ => Sky.Good.eval_sun ..⟩⟩

lemma periscope [N.Grouped] {v u : R.Place} (hu : u.SectorOf v) :
    EvalSetup w (N.loc u) u.law (fun ω => N.fiber (ω.expand v)) N.reg (N.periscope v) :=
  ⟨N.periscopeGood hu,b.loc _,fun _ => b.fiber _, _,b.gen.toBasic,inferInstance,
    N.snow,N.sun u,(fun ω => N.fiberSun (ω.expand v)),LightAPI.sun N _,fun _ => LightAPI.fiber N _,
    fun _ _ => ⟨Sky.Good.reg_sun ..,fun _ => N.periscope_sun hu ..⟩⟩

lemma sun_transfer [ThermalNaturalAPI] (v : R.Place) :
    ThermalTransfer N.gen N.snow (N.loc v) (N.sun v) w :=
  ThermalNaturalAPI.transfer _ _ b.gen.toBasic (b.loc v).toBasic (LightAPI.sun N v)

lemma fiber_transfer [ThermalNaturalAPI] {v : R.Place} (ω : v.Eval) :
    ThermalTransfer N.gen N.snow (N.fiber ω) (N.fiberSun ω) w :=
  ThermalNaturalAPI.transfer _ _ b.gen.toBasic (b.fiber ω).toBasic (LightAPI.fiber N ω)

end Bright
end LatticeModifications.Compression

end OAI.NumberTheory.Langlands
