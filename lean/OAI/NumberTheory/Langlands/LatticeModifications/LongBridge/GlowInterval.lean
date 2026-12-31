module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Margin
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Redirect
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest

/-! Intervals and the clear essential image. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT

variable [Serre.Available.{0}] {I : Type}

lemma fog_sq_cost {g : Fog I} {X Y : g.world} (q : Sq X Y) :
    g.ν Y = g.ν (q.hi.defect q.lo) := by
  obtain ⟨e⟩ := defect_iso q.hi q.lo q.proj_epic q.ker_proj
  exact g.ν_iso e

lemma fog_sq_kill {g : Fog I} {X Y : g.world} (q : Sq X Y) :
    g.depth Y = 0 ↔ (g.depth X).push q.hi ≤ q.lo := by
  rw [← q.proj_epic.cancel, Mor.seq_zero, Fog.natural,
    ← Mor.range_le_ker_iff, q.ker_proj, ← Mor.push_le_iff, ← Mor.range_seq,
    ← Fog.natural, Mor.range_seq, Sb.range_incl]

variable {U : UFrame I} {B : Machine I} {p : Lamps B} {d : WheelDial U p}

lemma glow_interval {X} (hx : d.Flat X) (H L : BL (d.roll X))
    (le : d.get L ≤ d.get H) (kill : (d.τ d.W X).push (d.get H) ≤ d.get L) :
    ∃ Y, ∃ q : Sq X (lamp U p Y), q.hi = d.get H ∧ q.lo = d.get L := by
  let q := Sq.interval (d.get L) (d.get H)
  have hi : q.hi = d.get H := Sq.interval_hi ..
  have lo : q.lo = d.get L := Sq.interval_lo le
  obtain ⟨Y, ⟨e⟩⟩ := (amberPath _).exists_beam U (Sq.piece (d.get L) (d.get H))
    (by
      rw [Fog.Finite, fog_sq_cost q, hi, lo]
      apply ne_of_lt
      apply lt_of_le_of_lt (ν_le_fee ..)
      rw [← hx.gap_lat (hx.get_thick H) (hx.get_thick L)]
      exact ENNReal.ofReal_lt_top)
    (by rwa [fog_sq_kill q, hi, lo, ← hx.valid.τ_W])
  exact ⟨Y, redirect q e, (redirect_hi ..).trans hi, (redirect_lo ..).trans lo⟩

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
