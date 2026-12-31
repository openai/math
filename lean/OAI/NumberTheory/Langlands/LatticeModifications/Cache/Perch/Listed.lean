module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bounty

/-!
# Single-station activation

Requirements for activating cache at a single station (no crossing).
Switching not assumed.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open Emission Supply Cuisine Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records}
variable {t : Twin} {M : Type} [GeneralizedBooleanAlgebra M]

structure Perch.Listed (h : Perch x U t.fx t.fy m)
    (p : x.Buttons) (s : ℕ → ℕ)
    (σ : Tide.Strait t) (r : Recipe U (x.lamp m) M) : Prop
    extends Tide.Ready U p s t m where
  valid : h.ValidAt p s
  sound : σ.Sound
  live : Tide.Live (m.station U t.face) r σ.Wide
  bountyX : r.Bountiful (m.station U t.face) (x.viewer m) σ.Wide (m.station U t.fx)
  bountyY : r.Bountiful (m.station U t.face) (x.viewer m) σ.Wide (m.station U t.fy)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
