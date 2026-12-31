module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blend

/-!
# Input tools about whiskering of cuts

General facts for good lamps used by shade comparison.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

class ShadeTools : Prop where
  cover {B} {p : Lamp B} (hp : p.Good) {X} (U : p.Cut X) :
    ∃ f : B.Arr X X, (p.eye.map f).range = U
  wr_range {B} {p : Lamp B} (hp : p.Good) {X} (f : B.Arr X X) (Y) :
    p.wr (p.eye.map f).range Y = (p.eye.map (B.A.wr f Y)).range
  wr_mono {B} {p : Lamp B} (hp : p.Good) {X} {U V : p.Cut X} (h : U ≤ V) (Y) :
    p.wr U Y ≤ p.wr V Y
  wr_deep {B} {p : Lamp B} (hp : p.Good) (X Y) :
    p.wr (p.deep (p.eval X)) Y = p.deep _
  wr_scalar {B} {p : Lamp B} (hp : p.Good) {a} (ha : p.Compatible a) {X} (U : p.Cut X) (Y) :
    p.wr ((a.app _).push U) Y = (a.app _).push (p.wr U Y)
  wr_bot {B} {p : Lamp B} (hp : p.Good) (X Y) : p.wr (⊥ : p.Cut X) Y = ⊥
  rectangle_cover {B} {p : Lamp B} (hp : p.Good) {X Y} {U : p.Cut X} (h : p.Free U)
      (f : B.Arr Y Y) :
    p.rectangle U (p.eye.map f).range =
      (p.eye.map (B.A.wl X f)).push (p.wr U Y)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
