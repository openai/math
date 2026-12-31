module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Seal
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
The "to pair" version of pulse reversal. A yearwise passive re-routing of
the pulse; unboxing support at the same time.
-/

open Program
open scoped Ac

namespace Word

variable (x y : Word e) (d : Away e.st x.text y.text)
    (g : Pulse M (together x.text y.text))

lemma pairInCat : In e.st (addr (x.cat y d).pkt) (addr (pair (x.with_word y d))) := by
  rw [addr_eq]
  have a := y.aboard.inLeft (x.with_word y d)
  have b := x.aboard.inRight (x.with_word y d)
  rw [x.addr_eq] at a
  rw [y.addr_eq] at b
  exact a.join b

@[instance_reducible]
def unpack (i : I) (h : Disjoint (x.text i) (y.text i)) :
    PktPerm ((x.cat y d).pkt.val.box i) ((pair (x.with_word y d)).val.box i) where
  reindex := ⟨fun _ => ((),()), fun _ => (), fun _ => rfl, fun _ => rfl⟩
  degree _ := deg_union h
  iso _ := (tLUnit _).symm

lemma unpack_eq (i : I) (h : Disjoint (x.text i) (y.text i)) (j) :
    ((Pulse.shot g).val i j).seq ((x.unpack y d i h).hom _ _) = (toPair g).val i j := by
  have w : deg (together x.text y.text i) = deg (x.text i) + deg (y.text i) - 0 := by
    rw [sub_zero]; exact deg_union h
  apply Mat.ext
  intro k l
  obtain ⟨t,rfl⟩ := (x.unpack y d i h).reindex.surjective l
  rw [PktPerm.seq_hom_at]

  unfold Ent.seq PktPerm.forth Ent.ofEq Mat.at MX.val Pulse.shot toPair
  rw [dite_eq_left w, Car.regrade_thenTo, Car.thenTo_regrade,
    ← Car.thenTo_change _ _ (add_zero _) w]
  refine congrArg (fun c => Car.regrade c w) ?_
  apply Car.ext
  erw [Car.arr_thenTo, Car.act_pure, Active.wr_passive, Pulse.car,
      Car.arr_mk, Car.arr_mk, Mor.seq_assoc, ← AF.map_seq]
  rfl

lemma unpack_bridge (b : e.Basic) :
    ∃ h : Bridge (fun _ => ⊥) (x.cat y d).pkt (pair (x.with_word y d)),
      ((Pulse.shot g).seq h.f).Same e.st.U (toPair g) := by
  let p := (x.cat y d).pkt
  let q := pair (x.with_word y d)
  let P (i) (f : YMat M i (p.val.box i) (q.val.box i)) :=
    ∀ j, ((Pulse.shot g).val i j).seq f = (toPair g).val i j
  have u : LocalZone e (fun _ => ⊥) := .of_forall fun _ => bot_le
  have t := bridgeVia (p := p) (q := q) rfl u P
  obtain ⟨h,s⟩ := t (by
    filter_upwards [d,b.good] with i v c
    exact ⟨_,_,.perm c (x.unpack y d i v) (fun _ => And.symm (c.left _)),
      x.unpack_eq y d g i v⟩)
  exact ⟨h,s.mono fun _ s j => s j j⟩

lemma toPair_uses (b : e.Basic) (d : Away e.st x.text y.text)
    {r} (a : (Pulse.shot g).Uses e.st.U r) : (toPair g).Uses e.st.U r := by
  obtain ⟨h,s⟩ := x.unpack_bridge y d g b
  exact (a.seq (h.uses.mono (.of_forall fun _ => bot_le))).congr s

lemma boot_pair [RoofLaw] {c : Course e} {flat} (a : c.Basics flat) (b : e.Basic)
    (k : e.Even flat (x.tag+y.tag)) (w : e.Switch (x.tag+y.tag) g) :
    Boot c e.unit (pair (x.with_word y d)) (toPair g) := by
  obtain ⟨h,s⟩ := x.unpack_bridge y d g b
  refine (((x.cat y d).boot_pulse g a b k w).seq (.ofIso h.go h.iso rfl) ?_).congr s
  exact fun z _ cz => compat.mpr ((compat.mp cz).of (x.pairInCat y d))

end Word

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
