module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail
public import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch
public import OAI.NumberTheory.Langlands.Probe.Repaint

/-! # Watch restriction along a tester rail -/

@[expose] public section

noncomputable section


-- Control defeq costs for composite functors
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail

open _root_.CategoryTheory Functor DG
variable {ι : Type} {S T : Test ι} (r : Rail S T) (C : DGCat.{0})

abbrev pull : Strict (T.Rep C) (S.Rep C) := r.F.pre C

theorem pane :
    (r.pull C).h ⋙ S.observe C =
      T.observe C ⋙ (whiskeringLeft ..).obj r.f := by
  suffices (r.pull C).h ⋙ underlying S.T C =
      underlying T.T C ⋙ (whiskeringLeft ..).obj r.F.h by
    unfold Test.observe
    rw [← Functor.assoc,this]
    change underlying T.T C ⋙ (whiskeringLeft ..).obj (S.gen ⋙ r.F.h) = _
    rw [r.gen]; rfl
  refine CategoryTheory.Functor.ext (fun X => DGCat.Obj.comp_h _ _) ?_
  intro X Y α
  refine NatTrans.ext (funext fun i => ?_)
  simp only [NatTrans.comp_app, eqToHom_app]
  exact (atV_pre r.F α i).trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

theorem pane_pt (x : S.Packet) :
    (r.pull C).h ⋙ (S.atPacket C x).h =
      (T.atPacket C (r.f.obj x)).h :=
  congrArg (fun w => w ⋙ (evaluation ..).obj x) (r.pane C)


variable [Fintype ι] {d : ι → ℕ} {M : Metal} [Probe.ComparisonAPI]

theorem display {U V} (a : Charter d S M U) (b : Charter d T M V)
    {z} (h : z ∈ Probe.upper) :
    (V z).Display (U z) (r.pull M.C).h := by
  obtain ⟨l,ll⟩ := a.lines
  have t : Lines T (fun x => r.f.obj (l x)) :=
    fun x => ⟨(r.rank _).trans (ll x).1, (r.label _).trans (ll x).2⟩
  refine (b.model t).toView.display (a.model ll) _
    ⟨_,⟨eqToIso (Strict.enh_h _)⟩⟩ ?_ h
  intro x X
  exact .of_iso ⟨(eqToIso (r.pane_pt _ (l x)).symm).app X⟩


variable {C} [Stable C] {G : Graph} {R : Roll G T.Packet M.C.Obj}
    {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}
    (w : Watch d M R p g)

abbrev follow := w.view ≫ DMap.mk (r.pull M.C).enh

def followIso : (r.follow w).h ≅ w.view.h ⋙ (r.pull M.C).h :=
  w.view.hComp _ ≪≫ isoWhiskerLeft _ (DMap.hMk _ ≪≫ eqToIso (Strict.enh_h _))

def panel : (r.follow w).h ⋙ S.observe M.C ≅
    (w.view.h ⋙ T.observe M.C) ⋙ (whiskeringLeft ..).obj r.f :=
  isoWhiskerRight (r.followIso w) _ ≪≫ isoWhiskerLeft _ (eqToIso (r.pane M.C))

variable {V} (b : Charter d T M V)

def back : Watch d M (R.via r.f) p g where
  view := r.follow w
  display a _ hz := ((w.display b hz).trans (r.display a b hz)).of_iso
    (r.followIso w).symm
  frame := (w.frame.via r.f).ofIso (g.postIso (r.panel w))

def vista (x : S.Packet) : (r.back w b).seen x ≅ w.seen (r.f.obj x) :=
  isoWhiskerRight (r.panel w) ((evaluation ..).obj x)

theorem vista_iso (x : S.Packet) (j) (h) :
    (r.back w b).iso j x h =
      (r.vista w b x).app _ ≪≫ w.iso j (r.f.obj x) h := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail

