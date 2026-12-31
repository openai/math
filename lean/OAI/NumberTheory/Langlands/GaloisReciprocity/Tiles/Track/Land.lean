module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Arena
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Landing from pier
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track

open Analysis.Langlands
open Logic.Langlands.Pulse

variable [Scope] {κ ε : HR}

def charge (J : Type) (ε : HR) := (Nat.card J : HR)^2 * (8*ε + 48*ε)

lemma charge_eq (J : Type) (ε : HR) :
    charge J ε = (56 * (Nat.card J : HR)^2) * ε := by unfold charge; ring

lemma coefficient (J : Type) : Limited (56 * (Nat.card J : HR)^2) := by
  convert limited_std (56 * (Nat.card J : ℝ)^2) using 1; pulse; rfl

lemma charge_fee {ε : HR} (h : Negligible κ ε) (J : Type) : Negligible κ (charge J ε) := by
  rw [charge_eq]; exact (coefficient J).moderate.mul_negligible h

variable [Clock]

lemma tiny_trans {X : ∀ [Tick], Type*} [∀ [Tick], MetricSpace X]
    {x y z : ∀ [Tick], X}
    (hx : Negligible κ (gap2 x y)) (hz : Negligible κ (gap2 y z)) :
    Negligible κ (gap2 x z) := by
  have h := hx.add hz
  refine (h.add h).mono (leO_of_le (gap2_nonneg ..) ?_)
  unfold gap2
  rw [← ink_add, ← ink_add]
  apply ink_le; pulse
  exact (pow_le_pow_left₀ dist_nonneg (dist_triangle ..) _).trans
    (by nlinarith only [sq_nonneg (dist x y - dist y z)])

namespace Stock

variable {o : ∀ [Tick], Arena} {L : ∀ [Tick], Mill}
  {C : ∀ [Tick], Climate L.S} {A : ∀ [Tick], Alphabet}
  {D : ∀ [Tick], Drum A} {J : Type} [Fintype J] [Nonempty J]
  {Q : ∀ [Tick], Kit o L D J}

variable [CornerAPI] (h : Stock C Q ε)
  {b c : ∀ [Tick], Band} {d : ∀ [Tick], Shot}

include h

lemma align (e : Jump o L b c) :
    Reel.Aligned C (Q.R b) (Q.S c) (charge J ε) :=
  CornerAPI.align h.works h.climate h.drum h.error (h.low e.base) (h.high e.top) (h.cross e)

lemma lands (f : Fine D κ ε) (a : Aim o L d)
    (p : Pier o L b c)
    (near : Negligible κ (gap2 ((Q.R b).center C) ((Q.S c).center C))) :
    Passes C Q d κ := by
  have rb := p.behind.base
  have su := p.behind.top
  have align := h.align p.behind
  have fee := charge_fee f.fee J
  have left := fee.mono (leO_of_le (gap2_nonneg ..) align.gap_sq)
  have seat : Seatback C (Q.S o.shim) o.start o.right d :=
    a.loaded.seatback C (by pulse; exact Q.S_band _) a.gap a.side a.shot a.district a.eq
  rw [gap2_comm] at near
  exact CornerAPI.fourth h.works h.climate h.drum
    (h.low rb) (h.high p.first) (h.high su) seat h.left h.kept h.right
    h.error (h.up rb p.up) (h.down p.first p.down) f.size f.fee left (tiny_trans near left)
    (fee.mono (leO_of_le (gap2_nonneg ..) align.right))

theorem direct (f : Fine D κ ε) (a : Aim o L d)
    (p : Pier o L b c) (j : Jump o L b c) :
    Passes C Q d κ :=
  h.lands f a p ((charge_fee f.fee J).mono (leO_of_le (gap2_nonneg ..) (h.align j).gap_sq))

end Stock
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
