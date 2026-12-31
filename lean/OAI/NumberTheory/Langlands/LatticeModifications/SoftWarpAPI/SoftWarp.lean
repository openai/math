module

public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs

/-!
A qualitative version of Warp, allowing anisotropy.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Compression ArithmeticIntersections.Meters EN Topology Filter Digit

class SoftWarpAPI : Prop where
  warp {ι : Type} [Fintype ι] [DecidableEq ι] {p : Nat.Primes}
      {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ} {M : Lab finiteKit}
      {z : Msg ι Unit M} {ε : ℝ}
      (hP : Player P w) (hz : z.Valid) (he : 0 < ε) :
    ∀ᶠ g in 𝓝 1, ∀ {T T' : Traj p ι}, StepOn T.M (slit p) → StepOn T'.M (slit p) →
      ∀ {t}, 0 ≤ t → T.See T' g t →
        dist (played P z T.Λ T.M t) (played P z T'.Λ T'.M t) ≤ ε * t * √w

end OAI.NumberTheory.Langlands.LatticeModifications
