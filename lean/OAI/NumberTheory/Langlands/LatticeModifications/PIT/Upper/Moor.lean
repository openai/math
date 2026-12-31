module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sailing
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader.Page
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Addr
public import OAI.CategoryTheory.Langlands.CatRat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Good contexts at a stamp, reading permissions there.
-/

open Program

structure Moor (e : Edict M D ι) (t : Stamp M) extends Context M D where
  ok : toContext.OK e.st
  at_stamp : toContext.stamp = t

variable {t : Stamp M} {h : Heading D ι} {r : Reader M D}

namespace Moor

variable (x : Moor e t)

abbrev fits (A) := x.Use e.st A
abbrev has (p : e.Packet) := x.fits (addr p)
abbrev dom (h) := x.domain e h

lemma lit {p} (d : x.dom h p) : t.LitAt e.st h (x.sheet * p.val) :=
  ⟨(congrArg (fun s : Stamp M => Marked e.st s.mark (x.sheet * p.val)) x.at_stamp).mp
     (x.ok.marked_mul (parcel p) d.1),d.2⟩

abbrev tag (p : e.Packet) := (x.sheet * p.val).tag

lemma supports (p : e.Packet) : e.st.F.supports (x.tag p).width :=
  x.ok.marked.approaches.supports.add (parcel p).approaches.supports

variable {m p : e.Packet} (a : x.has m)

@[instance_reducible]
def add : Moor e t where
  stamp := x.stamp
  pre := x.pre * m.val
  ok := {
    stamp := x.ok.stamp
    parcel := x.ok.parcel.mul (parcel m).free a.1
    before := (x.ok.before.union a.2).mono (x.ok.parcel.clean.use_mul (parcel m).clean)
  }
  at_stamp := x.at_stamp


lemma fits_add {A} (w : x.fits A) (d : Away e.st (addr m) A) : (x.add a).fits A :=
  ⟨(Away.of ((Away.symm w.1).join d.symm)
    (x.ok.parcel.clean.use_mul (parcel m).clean)).symm,w.2⟩

lemma tag_add (p) : (x.add a).tag p = x.tag p + m.val.tag := by
  change _ + (x.pre.tag + _) + _ = (_ + x.pre.tag + _) + _
  rw [← add_assoc, add_right_comm _ m.val.tag]
  rfl

lemma tag_pair (d : Compatible m p) : (x.add a).tag p = x.tag (pair d) := by
  rw [tag_add]
  change x.sheet.tag + p.val.tag + _ = _ + (_ + p.val.tag)
  rw [add_assoc,add_comm p.val.tag]

lemma dom_add (d : Compatible m p) (w : x.has p)
    (g : x.dom h (pair d)) : (x.add a).dom h p :=
  ⟨x.fits_add a w (compat.mp d), (congrArg h.Live (x.tag_pair a d)).mpr g.2⟩

include a in
lemma has_pair (d : Compatible m p) (w : x.has p) : x.has (pair d) :=
  (a.union w).mono (pairIn d)

end Moor


structure Permit (e : Edict M D ι) (h : Heading D ι) (t : Stamp M) (r : Reader M D) : Prop where
  basic : e.Basic
  via : ∃ a : Passage M D, a.PermissionAt e h t ∧ a.ReadsAt r e.st h t

lemma permit_signed (b : e.Basic) (v : r.Verified e) (t : Stamp M) :
    Permit e e.head t r := by
  obtain ⟨a,g,s⟩ := v.via
  refine ⟨b,_,?_,s.atStamp t⟩
  refine ⟨?_, fun x {_ _ _ _} _ => g.go x⟩
  intro p q f x y d
  apply g.growth _ _ _ x.lit y.lit
  · rw [d]; exact .of_forall fun _ => le_rfl
  · rw [d,Heading.relax,sub_self]; exact b.heading.zero

namespace Permit

variable (w : Permit e h t r) (x : Moor e t)
include w

lemma proper : r.Proper e x.toContext (x.dom h) :=
  let ⟨_,a,b⟩ := w.via
  Reader.proper_of_passage a b x.at_stamp x.ok

@[instance_reducible]
def eval : FullDom (x.dom h) ⥤ r.heart.C := (Reader.page (w.proper x)).eval

instance : (w.eval x).Additive := (Reader.page (w.proper x)).add

variable {C : Type*} [Category* C]

@[instance_reducible]
def see (F : C ⥤ e.Packet) (d : ∀ i, x.dom h (F.obj i)) : C ⥤ r.heart.C :=
  FullDom.lift F d ⋙ w.eval x


variable {F G : C ⥤ e.Packet} (d : ∀ i, x.dom h (F.obj i))

instance [Preadditive C] [F.Additive] : (w.see x F d).Additive := by
  unfold see
  infer_instance

def seeIso (d' : ∀ i, x.dom h (G.obj i)) (u : F ≅ G) :
    w.see x F d ≅ w.see x G d' :=
  let v : FullDom.lift F d ≅ FullDom.lift G d' :=
    NatIso.ofComponents (fun i => ⟨(u.app i).hom,(u.app i).inv,
      (u.app i).hom_inv_id,(u.app i).inv_hom_id⟩)
      (fun f => u.hom.naturality f)
  Functor.isoWhiskerRight v (w.eval x)

end Permit

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
