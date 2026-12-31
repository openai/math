module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.ReleaseMult
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeNat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib.RibTape

/-! # Realization of the freight cube via multiplication -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


variable (d : Bool) (p : Batch M.N) (i : I)

theorem band_fire {g q : Batch M.N} (e : Rib q g) :
    e.band.fire i = (M.bench i).F.map (M.reel i (e.val i)).hom :=
  M.fire_eq_reel ..

theorem hoist_fire (g : Batch M.N) {q} (e : Rib q (g.mul (cargo p))) :
    (M.bench i).F.map (hoist g (M.value p) e i).hom ≫ₐ
        (e.band.seq (ship d p g)).fire i =
      (M.bench i).F.map (cross d p g i) := by
  rw [Tape.fire_seq, band_fire, ← Mor.seq_assoc, ← AF.map_seq, hoist_reel]
  exact extend_ship ..

theorem banner_fire (s v x) :
    (M.bench i).F.map (hoist (stack s v x) (M.value p)
        (shiftR (cargo p) s v x) i).hom ≫ₐ (banner d p s v x).fire i =
      (M.bench i).F.map (cross d p (stack s v x) i) := by
  rw [banner_fac]
  exact hoist_fire ..

theorem cube_fire (s v x) :
    (M.bench i).F.map (gain s v (M.value p) x i).hom ≫ₐ (cube d p s v x).fire i =
      (M.bench i).F.map (cross d p (stack s v.box x) i) := by
  rw [cube_fac, banner_fac, ← Tape.assoc, ← Rib.band_wl, ← Rib.band_wr, ← Rib.band_trans]
  rw [Tape.fire_seq, band_fire, ← Mor.seq_assoc, ← AF.map_seq]
  exact (congrArg (fun k => (M.bench i).F.map k ≫ₐ _) (gain_reel _ i s v x)).trans
    (extend_ship ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
