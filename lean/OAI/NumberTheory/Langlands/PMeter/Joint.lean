module

public import OAI.NumberTheory.Langlands.PMeter.Read
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import OAI.NumberTheory.Langlands.Meter.Joint

/-!
# Fitting criterion for standard Borel meters
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α] [RankCC α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [StandardBorelSpace T]
    {m : PMeter α S} {n : PMeter α T}

theorem Commute.joint (h : m.Commute n) : m.Joint n := by
  rw [← joint_tight m n h.carrier rfl]
  exact Meter.Commute.joint ((commute_tight ..).mpr h)

theorem fits_iff : m.Fits n ↔ ∀ s, MeasurableSet s → n.Splits (m.cell s) := by
  refine ⟨fun h s _ => h.splits_cell s, fun h => ?_⟩
  have hx : n.Splits m.carrier := h univ MeasurableSet.univ
  have hc : (n.restrict m.carrier).Commute m := by
    refine ⟨hx.carrier_restrict, fun s hs t ht => ?_⟩
    rw [hx.cell_restrict, hx.cell_restrict, ← inf_assoc, ← inf_assoc _ _ (n.cell tᶜ),
      inf_eq_left.mpr (m.cell_le s)]
    exact h s hs t ht
  exact hc.symm.joint.fits.mono_right hx.restrict_le

end OAI.NumberTheory.Langlands.PMeter
