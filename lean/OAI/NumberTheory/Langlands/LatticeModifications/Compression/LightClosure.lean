module

public import OAI.NumberTheory.Langlands.Light
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyClear

/-! # Isometry at height zero -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN Lab ArithmeticIntersections

private theorem clear {R : Arith} {N : Sky finiteKit R} [N.Good]
    {A : Lab finiteKit} {x : State N.gen A} (h : x ∈ N.snow.set A) :
    N.height x = 0 :=
  le_antisymm h (WorldLaw.height_nonneg (W := N.world Empty.elim) x)

theorem lightAPI : LightAPI where
  sun N _ v _ _ hx _ hy := N.dist_sun_clear v (clear hx) (clear hy)
  fiber N _ _ ω _ _ hx _ hy := N.dist_fiberSun_clear ω (clear hx) (clear hy)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
