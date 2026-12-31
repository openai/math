module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.BoltChart
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneMotor

/-!
# Packet visibility of the bolt comparison isomorphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Ink

open CategoryTheory.Langlands
open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G] {H : Heart} {e : b.Eye H}
variable {R : Graded b.N G} {c : Coat R} {d : c.Ink b.A}

private theorem clear {J : Type} [Fintype J] {m n : Mount e} {p : J → Mount e}
    (i : ∀ j, Mor (p j).obj m.obj) (r : ∀ j, Mor m.obj (p j).obj)
    (hr : ∀ j, d.Visible m (p j) (r j))
    (sum : ∑ j, r j ≫ₐ i j = aid _)
    {f : Mor m.obj n.obj} (h : ∀ j, d.Visible (p j) n (i j ≫ₐ f)) :
    d.Visible m n f := by
  rw [← Mor.aid_seq f, ← sum, Mor.sum_seq]
  exact visible_sum _ _ fun j => by rw [Mor.seq_assoc]; exact (hr j).seq (h j)

variable (w : e.Power) (Z : b.N)

private theorem insert_sum {J : Fidx} (p : J → Apron b.N) (j : J) (X : b.N) :
    (w.T.right Z).map (e.eval.map (bipro.incl (fun j => (p j).plug X) j)) ≫ₐ (insertStep w Z (Apron.sum p) X).hom =
      (insertStep w Z (p j) X).hom ≫ₐ
        e.eval.map (bipro.incl (fun j => (p j).plug (X ⊗ₒ Z)) j) := by
  change _ ≫ₐ (w.move _ _).hom ≫ₐ e.eval.map _ =
    ((w.move _ _).hom ≫ₐ e.eval.map _) ≫ₐ _
  rw [← Mor.seq_assoc,w.wr_eq,e.active.wr_passive,Mor.seq_assoc,Mor.seq_assoc,
    ← e.eval.map_seq, Apron.incl_step_sum, ← e.eval.map_seq]

variable {J : Fidx} (g : J → G) (p : J → Apron b.N) (r : d.Adder)

private theorem packet_step (h : ∀ j, d.Made (p j)) (X) :
    let P x : Pkt b.N G := ⟨J, fun j => ⟨g j,(p j).plug x⟩⟩
    let y := X ⊗ₒ Z
    let m := Mount.bolt w Z (r.packet e (P X))
    let n := r.packet e (P y)
    let s := fun j => (p j).extend (R.v (g j))
    let f := insertStep w Z (Apron.sum s) X
    d.Visible m n f.hom ∧ d.Visible n m f.inv := by
  intro P y m n s f
  let l x j := c.plate e ((p j).plug x) (g j)
  let l' j := Mount.bolt w Z (l X j)
  let u j := insertStep w Z (s j) X
  let a x := (P x).sum R e.eval
  let a' : BiproData (fun j => (l' j).obj) := (w.T.right Z).mapBipro (a X)
  have k (j) : d.Visible (l' j) (l y j) (u j).hom ∧ d.Visible (l y j) (l' j) (u j).inv :=
    ink_step d w Z _ _ _ (h j)
  have e' (j) : a'.incl j ≫ₐ f.hom = (u j).hom ≫ₐ (a y).incl j :=
    insert_sum w Z s j X
  constructor
  · refine clear (p := l') a'.incl a'.proj
      (fun j => (r.visible_proj J (l X) (a X) j).bolt ..) a'.total (fun j => ?_)
    erw [e']
    exact (k j).1.seq (r.visible_incl J (l y) (a y) j)
  · refine clear (p := l y) (a y).incl (a y).proj
      (r.visible_proj J (l y) (a y)) (a y).total (fun j => ?_)
    have : (a y).incl j ≫ₐ f.inv = (u j).inv ≫ₐ a'.incl j := by
      erw [← (u j).hom_seq_eq_iff, ← Mor.seq_assoc, ← e', Mor.seq_assoc,f.hom_inv,Mor.seq_aid]
    erw [this]
    exact (k j).2.seq ((r.visible_incl J (l X) (a X) j).bolt ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Ink

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

variable {I : Type} (M : Machine I) (i : I)
variable {c : Coat (M.R i)} {d : c.Ink (M.bench i).A}
variable {H : Heart} {e : (M.bench i).Eye H}
variable (w : e.Power) (Z : M.N i)

private theorem knot (r : d.Adder) (s x : Atom (M.N i) Grade) (p) :
    let a := Rollout.pkg M i (.single s) x p
    let b := Rollout.pkg M i (.single (Column.plus s Z)) x p
    let m := Coat.Mount.bolt w Z (r.packet e a)
    let n := r.packet e b
    let f := (w.move _ Z).trans (e.eval.iso (Knot.step M i s Z x p))
    d.Visible m n f.hom ∧ d.Visible n m f.inv :=
  Coat.Ink.packet_step w Z
    (J := (Rollout.pkg M i (.single s) x p).idx)
    (fun j => s.g + x.g + (p.term j.2).g)
    (fun j => ((Knot.leaf M i).extend x.aux).extend (p.term j.2).aux) r
    (fun _ => ((Coat.issued d).extend _).extend _) s.aux


variable {M}
variable {D ι T : Type} [AddCommGroup D] [CategoryTheory.SmallCategory T]
    {B : Playbill M D ι} {G : DG.Graph}
    {X : Punch B G T} {E : Battery M} {v : Viewer M} {z : ℝ}

theorem Punch.Dot.bolt (x : X.Dot) (a : Stamp M)
    (h : Slipstream B.edict.st v E z)
    (i : I) {c : Coat (M.R i)} {d : c.Ink (M.bench i).A} (r : d.Adder) :
    let m := Coat.Mount.bolt (h.power i) (E i)
      (r.packet (v.lamp i).eye ((x.plate a).box i))
    let n := r.packet (v.lamp i).eye ((x.plate (a.overdrive E)).box i)
    let f := h.pulse (x.crank a E) i
    d.Visible m n f.hom ∧ d.Visible n m f.inv :=
  knot M i (h.power i) (E i) r (Punch.Dot.needle a i) (x.patch i) (x.right.box i)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
