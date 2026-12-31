module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleBeam

/-!
# Enough vehicle rays

Reparameterize the ray levels by the positive scale of the ramp.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {a : Appointment P}
variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L}

open scoped NNRat

private lemma ramp_level (h : v.m.IsRamp i.map) :
    ∃ s : ℚ≥0, 0 < s ∧ ∀ t : ℚ≥0,
      (v.legacy i).yaw ((t : ℚ) • x.P.bill x.P.desk.top) =
        v.m.bill v.U ((t*s) • v.m.Q.costs.scalar) := by
  obtain ⟨q,hq,e⟩ := h.good.scalar
  let s : ℚ≥0 := ⟨q,hq.le⟩
  refine ⟨s,hq,fun t => ?_⟩
  have level : (t : ℚ) • x.P.bill x.P.desk.top = x.P.bill (t • x.P.costs.scalar) :=
    (map_nnrat_smul _ _ _).symm
  rw [level]
  refine (h.convert_bill v.U _).trans (congrArg (v.m.bill _) ?_)
  apply h.mount.healthy.full.eCost_inj
  rw [h.good.eCost_depth, map_nnrat_smul, map_nnrat_smul, map_nnrat_smul,
    Costs.eCost_scalar, Costs.eCost_scalar, e, mul_smul]
  rfl

lemma Passenger.emits_levels [Bakery.Kit] (h : Passenger a i c) :
    ∃ K : ℚ, ∀ p : ℚ≥0, 0 < p → ∃ (z : Sun v.machine) (kill : Bool),
      z.Emits v.st.U P.bids (v.m.bill v.U (p • v.m.Q.costs.scalar)) kill ∧
      (K ≤ p → kill = true) := by
  obtain ⟨s,hs,r⟩ := ramp_level h.ramp
  obtain ⟨k,full⟩ := h.noon.full
  refine ⟨k*s,fun p hp => ?_⟩
  have pos := div_pos hp hs
  obtain ⟨f,b,e,w⟩ := full (↑(p/s)) pos
  have em := h.emits e
  rw [r, div_mul_cancel₀ _ hs.ne'] at em
  refine ⟨_,_,em,fun g => w ?_⟩
  rw [NNRat.coe_div]
  exact (le_div_iff₀ (show (0:ℚ) < s from hs)).mpr g

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
