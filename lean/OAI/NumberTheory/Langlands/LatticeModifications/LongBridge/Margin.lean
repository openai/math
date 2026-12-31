module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Slot
public import OAI.NumberTheory.Langlands.CubeGap
public import OAI.NumberTheory.Langlands.BL.BLBT

import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Layer gaps in the fee language. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

lemma defect_iso {C : Ac} [Abel C] {X Y : C} (S T : Sb X)
    {q : Mor S.obj Y} (e : q.Epic) (k : q.ker = S.incl.pull T) :
    Nonempty (IsoA Y (S.defect T)) := by
  let f := S.incl ≫ₐ T.proj
  have h : f.range = T.proj.push S := by rw [Mor.range_seq, Sb.range_incl]
  rw [Sb.defect, ← h]
  refine ⟨e.iso f.factor_epic ?_⟩
  rw [k, ← (Sb.incl_monic f.range).ker_seq f.factor, f.factor_incl,
    Mor.ker_seq, Sb.ker_proj]


namespace Dial

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I} (d : Dial g)
variable {s t : ℝ} {X Y : g.world}

variable {d} {L M : BL (d.roll X)}

lemma Flat.gap_fee (hx : d.Flat X) (l : L ≤ BL.base _) (M : BL (d.roll X)) :
    ENNReal.ofReal (gap L M) = fee g ((d.get L).defect (d.get M)) := by
  let R := L.layer M
  rw [BL.gap_eq_bGap, Length.eq_layer _ R, d.ofReal_len]
  exact fee_iso _ (defect_iso _ _ (hx.slot_epic l R) (d.slot_ker R)).some

lemma Flat.gap_lat (hx : d.Flat X) {S T : Sb X}
    (s : d.Thick S) (t : d.Thick T) :
    ENNReal.ofReal (gap (d.lat S) (d.lat T)) = fee g (S.defect T) := by
  rw [hx.gap_fee (hx.lat_le s), hx.get_lat s, hx.get_lat t]

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
