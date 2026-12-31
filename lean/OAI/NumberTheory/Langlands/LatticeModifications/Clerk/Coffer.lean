module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pick
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Photo
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest

/-!
# The Wheel coffer

The film in a coffer sees Pose prices physically.
Originating in *any one* contact program (Fan, Ω,
aperture etc.), the film at the auctioneer thus depends
on very little. At an audience batch we carry this film and
a chosen icon. Neither icon nor baseline for one physical toll
depends on Ω. The whole film is common across fans for fixed Ω.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk
open PIT Supply LongBridge Filter Pillar
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
variable {I : Type} {M : Machine I} {L : Lamps M} (r : PIT.Station I)
variable [Serre.Available.{0}] (d : WheelDial r.U L)
  (readout : (s.Pair → ℝ) → Plate L)

/-- Price in the physical readout, seen by this individual client. -/
def filmCut (a : Client M) (u : s.Pair → ℝ) : BL (d.roll (voice r L a)) :=
  d.photo (a.sees (readout u))

/-- Chamber film prism. -/
def prism (Ω : Worth.Mask S) (u : s.Pair → ℝ) (a : Client M) :
    Prism (Worth.Mask S) d where
  X := voice r L a
  film := {
    M := filmCut r d readout a u
    L K j t := filmCut r d readout a (u + Worth.link s (Ω ⊓ K) j t)
  }
/-- Base vault (Wheel plates, even before the peak program). -/
def base (u : s.Pair → ℝ) : Vault L :=
  fun k => readout (if k then addC u d.W else u)

/-- Chamber Chest at an audience. -/
def coffer (Ω : Worth.Mask S) (u : s.Pair → ℝ) (x : Qty) (b : Batch M.N) :
    Chest (Worth.Mask S) d b where
  vault := base r d readout u
  cabin := {
    prism := prism r d readout Ω u (pick r L x b).a
    icon := (pick r L x b).icon
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
