/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Skylight
public import OAI.NumberTheory.RankCircuits.Collision.Broadcast
public import OAI.NumberTheory.RankCircuits.Collision.Booth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

open Square.Prism
namespace Compass
variable (P Q : Phrase) (χ : Color)

/-- Comparator on this side of the chamber. -/
def song (κ : Aperture) (s : Slot) :=
  (adjoin
    (κ.φ z.main s ((F.twist χ s).move (R.spin P s (iid lane))))
    P.amp (Skylight.pennon z.main κ)).scale ε R.zoom.2.1

/-- Common echoed ramp. -/
def shaft (κ : Aperture) :=
  (hum P Q (Skylight.pennon z.main κ)).scale ε R.zoom.2.1

@[legal] lemma legal_song : Legal (R.song P χ) := by unfold song adjoin; legal
@[legal] lemma legal_shaft : Legal (R.shaft P Q) := by unfold shaft; legal

/-- The Low-high echo diagnostic reel. -/
def reel (p : HPrime) : Reel z.main p where
  A w s _ := R.song P χ (aperture p w s) s
  B w s t := R.song Q χ (aperture p w s) t
  P w s _ := R.shaft P Q (aperture p w s)
  legalA := by legal
  legalB := by legal
  legalP := by legal

lemma suffix {κ : Aperture} (ok : κ.OK z.main) :
    Suffix (QS 30000) κ (R.shaft P Q κ) := by
  have p : 0 ≤ std (amount P Q) := by standardize; exact amount_nn ..
  rw [shaft,hum,stack _ p R.zoom.1.le]
  exact Skylight.suffix ok (mul_nonneg R.zoom.1.le p) (by trop [R.tangent]) _

end Compass
end OAI.NumberTheory.RankCircuits.Collision
