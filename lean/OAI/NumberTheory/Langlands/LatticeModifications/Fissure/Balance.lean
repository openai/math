module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Barge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix

/-! # Gap scaling for a manifest -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply
open scoped Ac

def miss {B : Bench} (rev : Bool) (p : Lamp B) {X : p.C} (u v : Sb X) :=
  match rev with
  | false => p.gap u v
  | true => p.gap v u

variable {I : Type} {M : Machine I} {p : Lamps M} {i : I} {slots : Finset ℕ}

private theorem swing_pose {x : Atom (M.N i) Grade} {c} (e : deg c = x.g) :
    (M.R i).swing x e = ((⟨e,.refl _⟩ : Posture x _ _).iso (M.R i)).hom := by
  obtain rfl : word x = c := word_of e
  rw [← M.orient_eq, M.orient_posture _ e]

theorem Manifest.balance
    (P : Plate p) {Q : Plate p} {a : Pkt (M.N i) Grade}
    {z : a.idx → Entry M i} {L : (p i).Cut (M.wire i a)}
    (h : Manifest slots Q z L) (full : (p i).Full) (r) (rev : Bool) :
    miss rev (p i) (P.packet i a r) L =
      ∑ j, miss rev (p i) (P.signed i (z j).crowd (r j)) ((z j).desk Q) *
        (M.bench i).rank (a.term j).aux := by
  obtain ⟨e,k⟩ := h.2
  obtain ⟨w⟩ := full.runs
  let d : Dial M i a (fun j => (z j).crowd) (fun j => (a.term j).aux) :=
    ⟨.refl _,fun j => ⟨e j,.refl _⟩⟩
  have hp := d.seam_cut w full.bright P r
  have hq : (d.seam w).Cut (fun j => (z j).desk Q) L := by
    rw [k, Dial.seam, Fuse.Seam.Cut]
    refine (full.bright.coil_cut _ _ _ _).trans ?_
    apply eq_of_forall_ge_iff
    intro U
    rw [Cable.cut_le, Finset.sup_le_iff]
    simp only [Finset.mem_univ,true_implies]
    refine forall_congr' fun j => ?_
    erw [Entry.offer, swing_pose, ←Mor.seq_push, ←AF.map_seq]
    rfl
  cases rev
  · exact full.mix_gap hp hq
  · exact full.mix_gap hq hp

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
