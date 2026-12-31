module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cons
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Assemble
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Addr
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Null

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
A relief band, launched locally off an initial packet.
-/

open Program

structure Spar (p : e.Packet) (l : Launch M D) (d : D) : Prop where
  basic : e.Basic
  eff : e.head.eff d
  lic : l.Local e
  fresh : Away e.st (addr p) l.all

namespace Spar

variable {p : e.Packet} {l : Launch M D} {d : D}
   (s : Spar p l d)

abbrev L := (launch_runs s.basic s.lic).cube
abbrev band := (band_runs s.basic s.eff s.lic).cube

lemma compat (v) : Compatible p (s.band.obj v) :=
  Upper.compat.mpr (s.fresh.of (.of_forall (use_all l (Fin.tail v))))

/-- Whiskered band cube. -/
@[instance_reducible]
def box := acted s.band s.compat

lemma box_map {v w} (f : v ⟶ w) :
    (s.box.map f) = e.program.arrow _ _
      (((l.band d).map (Cube.le f)).wl p.val.box) :=
  whisk_arrow (s.compat _) (s.compat _) ((band_runs s.basic s.eff s.lic).go (Cube.le f))

lemma box_go {v w} (h : v ≤ w) :
    e.program.Go false (s.box.obj v).val (s.box.obj w).val
      (((l.band d).map h).wl p.val.box) :=
  .wl (s.band.obj v).ok (s.band.obj w).ok p.ok ((band_runs s.basic s.eff s.lic).go h)

variable (b : Bool)

-- Compare b-face by tag alignment to launch off tilted packet.


@[instance_reducible]
def turn (p : e.Packet) (d : D) (b : Bool) : e.Packet :=
  ⟨p.val.as (if b then p.val.tag + .pure (-d) else p.val.tag),
    by cases b; exact p.ok; exact tilt_ok p _⟩

lemma ready (v) : Compatible (turn p d b) (s.L.obj v) :=
  Upper.compat.mpr (s.fresh.of (.of_forall (use_all l v)))

lemma agree (v) :
    (pair (s.ready b v)).val.tag = (s.box.obj (front b v)).val.tag := by
  cases b
  · exact congrArg (_ + ·) (add_zero _).symm
  · change _ + _ + _ = _ + (_ + _)
    rw [add_right_comm,add_assoc]
    rfl

lemma equal_go (v) :
    e.program.Go false (pair (s.ready b v)).val (s.box.obj (front b v)).val (MX.id _ _) :=
  same_go (p := (pair (s.ready b v)).val) (s.agree b v)

lemma same_sq {U : UFrame I} {p q} (f : MX M p q) :
    (f.seq (.id _ _)).Same U ((MX.id _ _).seq f) := by rw [MX.id_seq,MX.seq_id]

lemma id_same {U : UFrame I} (p) :
    ((MX.id M p).seq (.id _ _)).Same U (.id _ _) := by rw [MX.id_seq]

@[instance_reducible]
def align (v) : pair (s.ready b v) ≅ s.box.obj (front b v) :=
  arrowIso (s.equal_go b v)
    (same_go (p := (s.box.obj (front b v)).val) (s.agree b v).symm)
    (id_same _) (id_same _)


def faces : acted s.L (s.ready b) ≅ prepend b ⋙ s.box :=
  NatIso.ofComponents (s.align b) (fun {v w} f => by
    have r := launch_runs s.basic s.lic
    have h := r.go (Cube.le f)
    change whisk (s.ready b v) (s.ready b w) (e.program.arrow _ _ (l.board.map (Cube.le f))) ≫ _ =
        _ ≫ s.box.map _
    rw [whisk_arrow _ _ h,s.box_map]
    exact Program.arrow_square
      (.wl (r.ok _) (r.ok _) (turn p d b).ok h)
      (s.box_go (Cube.le ((prepend b).map f)))
      (s.equal_go b v) (s.equal_go b w) (same_sq _))

lemma null : e.program.test.null (tot s.box) :=
  null_prepend _ _ fun b =>
    iso_null (s.faces b) (acted_launch_null s.basic s.lic
      (Course.basics_full True).toStable (invited s.basic s.lic) _)

end Spar

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
