module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Convoys
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {n : ℕ} {J : I → Type} {i : I}
variable {e : Edict M D ι}
variable {l : Launch M D}


abbrev Boats (l : Launch M D) (e : Edict M D ι) := ∃ a b, l.OK e a b

abbrev singleSeats (l : Launch M D) : Seats l.board (fun _ => Unit) :=
  fun _ _ => .refl _

lemma Stationary.boat (v : Stationary e o B) (w : Boats l e) :
    Vehicle e.st o e.head l.board (singleSeats l) l.fee := by
  obtain ⟨_,_,a⟩ := w
  refine ⟨fun u => (a.parcel u).free,?_,?_,?_⟩
  · intro u; simp [Launch.board, Launch.obj, level]
  · exact fun _ _ _ _ _ _ h => (h (Subsingleton.elim ..)).elim
  · intro _
    obtain ⟨Y,_,_,_,f,b,p⟩ := v.app.motion _ _ (a.motion l.q (.of_forall fun _ => rfl))
    refine ⟨Y,_,f,p,?_⟩
    exact (sparks (a.sound.mono fun _ h => h.1) b).mono fun _ t _ x => t.jump x

lemma afloat {x : Context M D} (a : x.Use s l.all) (u) :
    x.Use s (l.board.obj u).box.use :=
  a.mono (.of_forall (l.use_subset_all _))

lemma Boats.comm (w : Boats l e) : l.board.Comm e.st.U := by
  obtain ⟨_,_,a⟩ := w
  constructor
  · intro u
    filter_upwards [a.sound] with i hi j
    funext k t
    cases k
    cases t
    exact (hi.1.id j u).trans (Mat.id_same _ _ ((l.board.obj u).box i) ()).symm
  · intro u v z b c
    filter_upwards [a.sound] with i hi j
    funext k t
    simp only [MX.val, MX.seq, Launch.board, Mat.seq]
    show ∑ _ : Unit, ((l.q i).walk j b).seq ((l.q i).walk j c) = _
    rw [Fintype.sum_unique]
    exact hi.1.seq j b c


lemma Stationary.launch [Serre.Available.{0}] (v : Stationary e o B)
    (up : ClearSky e.st o e.head) (w : Boats l e)
    {x : Context M D} (a : x.OK e.st) (u : x.Use e.st l.all)
    (live : (l.board.wl x.sheet).Live e.head) :
    (o.lease e.st).Cube (l.board.wl x.sheet) := by
  let g := v.boat w
  intro i j d
  have h := v.fees up g.ok w.comm (g.fees v.toFirm) d
  exact v.paygo (g.ok _) (g.ok _) h x a (afloat u _) (afloat u _) (live _) (live _)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
