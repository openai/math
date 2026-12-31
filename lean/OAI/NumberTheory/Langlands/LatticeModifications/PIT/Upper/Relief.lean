module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cure
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Launch

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
License relief and yaw shifts; running bands.
-/

open Program

lemma tilt_ok (p : e.Packet) (d : D) : e.program.ok (p.val.tilt d) := by
  have h := e.ok_iff.mp p.ok
  refine e.ok_iff.mpr ⟨⟨?_, h.allowed, ?_⟩,h.usage,h.bound⟩
  · change Approaches _ _ (_ + 0) (_ + 0)
    simpa only [add_zero] using h.approaches
  · filter_upwards [h.term] with i hi j
    refine ⟨(hi j).1, (hi j).2.trans ?_⟩
    exact (add_zero _).symm

@[instance_reducible]
def tilt (p : e.Packet) (d : D) : e.Packet :=
  ⟨_,tilt_ok p d⟩

lemma tilt_zero (p : Sheet M.N D) : p.tilt 0 = p :=
  Sheet.ext rfl (add_zero _)

variable (b : e.Basic)
include b

lemma rooted (p : e.Packet) (d : D) :
    e.loom.Pass ((e.pure d).val * p.val) (tilt p d).val (Rib.left _) :=
  Loom.pass b.good (add_comm ..) (Rib.guarded_left b.good _)

variable {p q : e.Packet}

lemma shift_go {f} (h : e.program.Go false p.val q.val f) (d : D) :
    e.program.Go false (tilt p d).val (tilt q d).val f := by
  rw [← Rib.inv_hom_seq (Rib.left _) f,Rib.left_nat]
  exact .seq (e.pure_compatible d p) (rooted b p d).2
    (.seq (e.pure_compatible d q) (.wl p.ok q.ok (e.pure d).ok h) (rooted b q d).1)


variable {d : D} (h : e.head.eff d)
include h

lemma relax (p : e.Packet) :
    e.program.Go false p.val (tilt p (-d)).val (MX.id _ _) := by
  have high : e.program.Go false e.unit.val (e.pure (-d)).val (MX.id _ _) :=
    .invited ⟨.extra (.relief h),MX.uses_id,b.good.id _⟩
  have g := Loom.wr b.good high e.unit.ok (e.pure (-d)).ok p.ok
    (e.compatible_symm (e.pure_compatible _ _)) (e.compatible_symm (e.pure_compatible _ _))
  rw [MX.wr_id] at g
  rw [← Rib.inv_hom (Rib.left p.val.box), ← MX.id_seq (Rib.left _).hom]
  exact .seq (e.pure_compatible 0 p) (Loom.left b.good p.val).2
    (.seq (e.pure_compatible (-d) p) g (rooted b p (-d)).1)

omit b h in
lemma same_go {p : Sheet M.N D} {t} (g : p.tag = t) :
    e.program.Go false p (p.as t) (MX.id _ _) := by subst t; exact .id _

lemma cross_go {f} (g : e.program.Go false p.val q.val f) {x y : Bool} (k : x ≤ y) :
    e.program.Go false (tilt p (if x then -d else 0)).val (tilt q (if y then -d else 0)).val f := by
  rcases eq_or_lt_of_le k with rfl|lt
  · exact shift_go b g _
  obtain ⟨rfl,rfl⟩ : x = false ∧ y = true := (by decide : ∀ x y : Bool, x < y → x = false ∧ y = true) x y lt
  rw [← MX.seq_id f, ← MX.id_seq f]
  exact .seq q.ok (.seq p.ok (same_go (p := (tilt p 0).val) (add_zero _)) g) (relax b h q)


lemma band_runs {l : Launch M D} (u : l.Local e) :
    e.program.Runs (l.band d) where
  ok v := tilt_ok ((launch_runs b u).cube.obj (Fin.tail v)) _
  go {v w} k :=
    cross_go (p := (launch_runs b u).cube.obj (Fin.tail v))
      (q := (launch_runs b u).cube.obj (Fin.tail w))
      b h ((launch_runs b u).go (show Fin.tail v ≤ Fin.tail w from fun _ => k _)) (k 0)
  comm := {
    id v := (launch_runs b u).comm.id (Fin.tail v)
    seq {v w x} k j := (launch_runs b u).comm.seq
      (show Fin.tail v ≤ Fin.tail w from fun _ => k _)
      (show Fin.tail w ≤ Fin.tail x from fun _ => j _) }


end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
