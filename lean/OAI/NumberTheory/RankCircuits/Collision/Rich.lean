/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.ReplayEcho
public import OAI.NumberTheory.RankCircuits.Collision.ReplayChart
public import OAI.NumberTheory.RankCircuits.Collision.Takes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


namespace Compass
open Square Igneous Freeze VF ScaleSeq Por Assembly Window SQ Eng

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

theorem rich [Passage] (u : Por.Span F ξ ε) : Rich R := by
  intro I E L j χ leg hc hr
  have q i : Bandpass L.d (L.slot i) := fun h => (leg.rank h).2 i
  constructor
  · intro _
    exact ⟨_,R.takes L leg j χ (fun e =>
      R.ticketed _ u _ _ j (q (L.step e).low) (q (L.step e).high) hc hr)⟩
  · intro i
    let T (i) : Phrase := ⟨L.d,L.slot i,j,q i⟩
    exact R.demonstrated u (T (i,true)) (T (i,false)) L.ret leg.prime (leg.pairs i) rfl hc

end Compass
end OAI.NumberTheory.RankCircuits.Collision
