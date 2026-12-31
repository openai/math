module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.MultNatural
import OAI.NumberTheory.Langlands.LatticeModifications.MultCoherent
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.ReleaseAuth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib.RibTape

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.BannerGain

/-! # Release realizes multiplication (bridge) -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


variable (d : Bool) (p v : Batch M.N) (i : I)

theorem extend_ship :
    (M.bench i).F.map (M.extend i (v i) (M.value p i)) ≫ₐ (ship d p v).fire i =
      (M.bench i).F.map (cross d p v i) := by
  have h :
      (M.bench i).F.map (M.extend i (v i) (M.value p i)) ≫ₐ
          ((Tape.release M p).wl v).fire i =
        (M.bench i).F.map (M.mult i (v i) (p i)) := by
    change (M.bench i).F.map (M.extend i (v i) (M.wire i (p i))) ≫ₐ
      M.fire i ((M.release i (p i)).wl (v i)) = _
    rw [Machine.extend, AF.map_seq, Mor.seq_assoc, ← Machine.mult_wl,
      ← (M.bench i).A.wl_passive, ← Mor.seq_assoc, ← Active.wl_seq,
      Machine.cap_release, Active.wl_aid, Mor.aid_seq]
  rw [ship, Tape.fire_seq, ← Mor.seq_assoc, h]
  cases d
  · exact M.mult_braid i (v i) (p i)
  · simp only [orient, joint, Rib.band_refl, Tape.fire_id, Mor.seq_aid, cross]

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
