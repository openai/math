module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MixerLamp

/-!
# Dial chart for lamp cables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

theorem Lamp.Bright.wr_iso {B : Bench} {p : Lamp B} (g : p.Bright) {X Y Z}
    (U : p.Cut X) (e : IsoA Y Z) :
    (p.eval.map (X ◁ₐ e.hom)).push (p.wr U Y) = p.wr U Z := by
  apply le_antisymm (g.wr_natural ..)
  have h := (p.eval.map (X ◁ₐ e.hom)).push_mono (g.wr_natural U e.inv)
  rw [← Mor.seq_push, ← AF.map_seq, ← wl_seq, IsoA.inv_hom, tMap_aid, AF.map_aid,
    Mor.aid_push] at h
  exact h

variable {I J K : Type} {M : Machine I} {i : I} {l : Lamps M}

theorem Plate.atom_posture (P : Plate l) (g : (l i).Bright)
    {t : Atom (M.N i) Grade} {A X} (a : Posture t (deg A) X) (r : Slip M i) :
    P.atom i t r =
      ((l i).eval.map (a.iso (M.R i)).hom).push
        ((l i).wr (P.signed i A r) X) := by
  obtain rfl : word t = A := word_of a.deg
  let c : Posture t _ _ := ⟨a.deg,.refl _⟩
  have e : a = c.via a.aux := by
    cases a with | mk h b =>
      dsimp only [c, Posture.via]
      congr
      cases b; simp [IsoA.trans,IsoA.refl]
  erw [e, Posture.iso_via, AF.map_seq, Mor.seq_push]
  erw [g.wr_iso, Plate.atom,
    Machine.orient_posture _ _ a.deg]
  rfl

namespace Dial

variable [Fintype J] [Fintype K]
variable {p q : Pkt (M.N i) Grade}
variable {A : J → Tokens} {X : J → M.N i}
variable {B : K → Tokens} {Y : K → M.N i}
variable (a : Dial M i p A X) (b : Dial M i q B Y)

def cord (o : Lamp (M.bench i)) :
    Cable (fun j => o.eval (M.V i (A j) ⊗ₒ X j)) (o.eval (M.wire i p)) :=
  a.cable.map o.eval

theorem cord_cut (g : (l i).Bright) (P : Plate l) (r : p.idx → Slip M i) :
    (a.cord (l i)).cut
      (fun j => (l i).wr (P.signed i (A j) (r (a.idx j))) (X j)) =
    P.packet i p r := by
  apply eq_of_forall_ge_iff
  intro U
  rw [Cable.cut_le, Plate.packet, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]
  rw [← a.idx.forall_congr_right]
  refine forall_congr' fun j => ?_
  rw [P.atom_posture g (a.pos j)]
  erw [← Mor.seq_push, ← AF.map_seq]
  exact Iff.rfl

theorem cord_cell (o : Lamp (M.bench i)) (f : Mat (M.R i) (M.bench i).A p q) (j k) :
    (a.cord o).incl j ≫ₐ o.eye.map (M.fire i f) ≫ₐ (b.cord o).proj k =
      o.eye.map (a.entry b f j k) := by
  rw [← a.cell, Bench.Eye.map_seq, Bench.Eye.map_seq]
  rfl

variable {o : Lamp (M.bench i)}

def seam (w : o.eye.Power) :
    (Lamp.mixer w X).fuse.Seam
      (fun j => o.eval (M.V i (A j))) (o.eval (M.wire i p)) :=
  Lamp.coil w X (a.cord o)

theorem seam_cut (w : (l i).eye.Power) (g : (l i).Bright)
    (P : Plate l) (r : p.idx → Slip M i) :
    (a.seam w).Cut (fun j => P.signed i (A j) (r (a.idx j))) (P.packet i p r) := by
  rw [seam, Fuse.Seam.Cut]
  exact (g.coil_cut _ _ _ _).trans (a.cord_cut g ..)

section
variable {C : J → Tokens} (b : Dial M i q C X)
variable (f : Mat (M.R i) (M.bench i).A p q)
variable (t : ∀ j, (M.bench i).Arr (M.V i (A j)) (M.V i (C j)))

structure Diagonal : Prop where
  diag j : a.entry b f j j = (M.bench i).A.wr (t j) (X j)
  off {j k} : j ≠ k → a.entry b f j k = 0

variable {a b f t}

theorem Diagonal.arrow (h : a.Diagonal b f t) (w : o.eye.Power) :
    (a.seam w).Arrow (b.seam w)
      (fun j => o.eye.map (t j)) (o.eye.map (M.fire i f)) := by
  rw [seam, seam, Lamp.coil_arrow]
  intro j
  apply (b.cord o).ext_in
  intro k
  rw [Mor.seq_assoc, cord_cell, Mor.seq_assoc]
  obtain rfl|ne := eq_or_ne j k
  · rw [h.diag, Cable.diag, Mor.seq_aid, Bench.Eye.map_wr]
  · rw [h.off ne, Cable.off _ ne, Mor.seq_zero, Bench.Eye.map_zero]

end
end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
