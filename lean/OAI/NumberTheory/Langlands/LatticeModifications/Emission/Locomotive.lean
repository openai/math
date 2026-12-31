module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Hum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-!
# Core calibration transport for bare depots: criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open DG _root_.CategoryTheory Lab
open Supply
variable {K : Ac.{0}} [Tensor K]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {I J : Type} {S : Theme I} {T : Theme J}
    {U : UFrame I} {V : UFrame J}
    {x : Years K S} {y : Years K T} {k : TFun N K}
    [Serre.Available.{0}]

namespace Years.Hum
variable (h : x.Hum k) (U) (c : Seal.Mode)

/-- Within one system of years. -/
structure Drives : Prop where
  here {p s F m} : x.Grown U p s F m →
    (h.rail U c F m).Cruise (h.rail U c F m) (𝟙 _)
  incl {p s F m n r} : x.Incl U p s F m n r →
    (h.rail U c F m).Cruise (h.rail U c F n) ((bareDepot K c).incl U x F m n)
  gate {p s F G m} : (bareDepot K c).Gate U x p s F G m →
    (h.rail U c F m).Ride (h.rail U c G m) ((bareDepot K c).enter U x F G m)
  gate_inv {p s F G m} [IsIso ((bareDepot K c).enter U x F G m)] :
    (bareDepot K c).Gate U x p s F G m →
    (h.rail U c G m).Ride (h.rail U c F m) (inv ((bareDepot K c).enter U x F G m))

end Years.Hum

class DriveLaw (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  local_drive [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {S : Theme I} {x : Years K S} {k : TFun N K}
    (h : x.Hum k) (U : UFrame I) [U.CI] (c : Seal.Mode) : h.Drives U c
  air [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I J : Type} {S : Theme I} {T : Theme J}
    {U : UFrame I} {V : UFrame J} [U.CI] [V.CI]
    {x : Years K S} {y : Years K T} {b : U.Branch V}
    {f : Shift x b y} {p q s F m n r} {k : TFun N K}
    (h : x.Hum k) (g : y.Hum k) (c : Seal.Mode) :
    f.Air p q s F m n r →
    (h.rail U c F m).Cruise (g.rail V c F n) ((bareDepot K c).emit f F m n)

variable [DriveLaw N]

lemma Years.Hum.drives (h : x.Hum k) (U : UFrame I) [U.CI] (c : Seal.Mode) : h.Drives U c :=
  DriveLaw.local_drive h U c

lemma Years.Grown.warm {p s F m} (i : x.Grown U p s F m) [U.CI]
    (h : x.Hum k) (c : Seal.Mode) : (h.rail U c F m).Warm :=
  ((h.drives U c).here i).left

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
