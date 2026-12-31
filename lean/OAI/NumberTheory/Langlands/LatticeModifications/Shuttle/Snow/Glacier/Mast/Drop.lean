module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.Mast.Unfurl

/-!
# Routing at ports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

namespace Glacier
variable (g : Glacier H r)

open Probe _root_.CategoryTheory
variable {d : A → ℕ}

namespace Mast

variable {g}
variable (m : g.Mast v d)

open DG
variable [Db.Law]
variable {L : Raw H v ⥤ SubLine d r.patch ⥤ (vista H.st.U v).Obj}
variable {J : Raw H v ⥤ SubLine d r.patch ⥤ Pole d ⥤ (vista H.st.U v).Obj}

variable {p : g.Port} (i : p.Visit) {x} (a : p.Carries x)

abbrev drop : Raw H v := ⟨_,a.grown _⟩

omit [Db.Law] in
lemma neck : Nonempty (Route H.st.U v ((slot M x).mul i.query)
    (tag i.stamp (drop (v:=v) a))) := by
  apply Route.exists_perm
  filter_upwards [a.sub,i.total] with y h k
  refine ⟨{
    reindex := {
      toFun := fun _ => ((),())
      invFun := fun _ => ((),())
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    iso := fun _ => tBraid ..
    degree := fun _ => ?_
  }⟩
  change deg (x.w y) + i.bill y =
    dues i.stamp.text y + deg (x.w y \ p.slack y)
  rw [← strip h,← k,add_assoc]
  exact add_comm ..

variable (e : Route H.st.U v ((slot M x).mul i.query) (tag i.stamp (drop (v:=v) a)))

def course (z) :
    Route H.st.U v (((slot M x).mul (m.dawn.tile z)).mul i.query)
      (soloPlate m.dawn i.stamp (drop a) z) :=
  (Route.shimmy _ _ _ _ _).seq (e.wr _)

omit [Db.Law] in
include e in
lemma courseLive (z) :
    Snow.soloLive m.dawn i.stamp (drop a) z :=
  ⟨whiten a.white (support (g:=g) _) (Face.extend_nonneg z.2),
   (m.course i a e z).symm.clear ((m.echo i a z).clear m.bright)⟩

include a in
lemma call (h : Returns m.dawn m.o.h) :
    Sounding m.dawn (slot M x) i.query := by
  have w := (a.pack p).patch
  obtain ⟨F,⟨s⟩,l⟩ := h i.stamp (drop a) i.normal
    (i.fits w (p.basin a.wide)) (i.fits m.o.patch (m.o.inc.trans .left))
  obtain ⟨e⟩ := neck (v:=v) i a
  exact ⟨_, ⟨{
    add := s.add
    face z := (m.course i a e z).via (s.face z (m.courseLive i a e z))
    edge z z' k := ((Route.shimmy₂ _ _ _ _ _).seq (e.wr_trace _)).via (s.edge z z' _ _ k)
  }⟩,l⟩

lemma heard (s : Single m.p.w m.t.stamp L)
    (b : Double m.p.w m.dawn m.t.stamp J)
    (l : ∀ c z, Long ((J.obj c).obj z))
    (e : Returns m.dawn m.o.h) :
    m.Heard L J :=
  ⟨fun t => ⟨m.soloBook t s⟩,fun t => ⟨m.jointBook t b⟩,
    l, fun _ i _ a => m.call i a e⟩

end Mast
end Glacier
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
