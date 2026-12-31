module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tug
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Bearing

/-!
# Following one ray with actor frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Lab Kneeboard

variable {ι : Type} {L : Lab ι} {V : Venue L} {Q G : Graph}

namespace Tug
open Collapse Crank Armed Graph Rep

lemma joint_comp {E : DGCat.{0}} {D : Device E} {x y z : D.Cell}
    {f : x.X ⟶ y.X} {g : y.X ⟶ z.X} (i : Device.Joint x y f) (j : Device.Joint y z g) :
    Device.Joint x z (f ≫ g) := by
  unfold Device.Joint at *
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, j, ← Category.assoc, i, Category.assoc]

section

variable {C : DGCat.{0}} (S : Streak C)

def trail (F : Enh C C) : Ray (Enh C C) := S.toRay.map (F.pre C).h

private lemma trail_seg (F : Enh C C) (s : Seg) (Z) :
    atV ((trail S F).seg s) Z = atV (S.seg s) (F.ob Z) := atV_pre ..

variable {m : Mark C}

private lemma retarget (h : S.Hits m) (X) (w : X ≅ (S.obj all.l).ob X) :
    ∃ j : (S.obj all.r).ob X ≅ m.obj X,
      w.hom ≫ atV (S.seg all) X ≫ j.hom = m.arrow X := by
  obtain ⟨i, j, k⟩ := h X
  refine ⟨j ≪≫ m.h.mapIso (i ≪≫ w.symm), (cancel_epi (i ≪≫ w.symm).hom).mp ?_⟩
  rw [m.naturality, k]
  simp

lemma trail_arr (h : S.Hits m) (F) (i : F ≅ (trail S F).obj all.l) (Z) :
    ∃ j : ((trail S F).obj all.r).ob Z ≅ m.obj (F.ob Z),
      atV (i.hom ≫ (trail S F).seg all) Z ≫ j.hom = m.arrow (F.ob Z) := by
  rw [atV_comp]
  obtain ⟨j, k⟩ := retarget S h (F.ob Z) (isoV i Z)
  refine ⟨j, (Category.assoc ..).trans ?_⟩
  rw [trail_seg]
  exact k

end

private lemma trail_on (S : Streak V.C) (F) (X : Q.Rep V.C.Obj) :
    ((trail S F).map (log X)).Tracks (S.on ((log X).obj F)) := by
  refine ⟨⟨fun t => isoMk (fun i => Iso.refl _) ?_, ?_⟩⟩
  · intro i j g
    exact (Category.comp_id _).trans (((S.obj t).comp_h_map F (X.map g)).trans
      (Category.id_comp _).symm)
  · intro s
    ext i
    exact (Category.comp_id _).trans ((trail_seg S F s (X.obj i)).trans
      (Category.id_comp _).symm)

private lemma tracks (S : Streak V.C) {X Y : Q.Rep V.C.Obj} (i : X ≅ Y) :
    (S.on X).Tracks (S.on Y) := by
  refine ⟨⟨fun t => (postF (S.obj t).h).mapIso i, ?_⟩⟩
  intro s
  ext v
  exact (atV_nat (S.seg s) (i.hom.app v)).symm


open PIT
variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {X : (Q.box (relief eff)).Rep V.C.Obj}
variable {A : G.Rep (Enh V.C V.C)} (b : Armed V X A) {r : Rudder Q G}
variable (d : Handle (r.rear eff) (shadow A) X)
variable {x y : (device A).Cell} {p : Heading L} {w : D}

def Tags (w : D) (x : (device A).Cell) : Prop :=
  ∃ u, d.Bearing w u ∧ Reads d x u

include b

lemma tags_align (h : Tags d w x) (k : Tags d w y)
    (f : Inlet V p x.X) (g : Inlet V p y.X) :
    ∃ i : x.X ≅ y.X, Device.Joint x y i.hom :=
  let ⟨_, e, u⟩ := h
  let ⟨_, e', v⟩ := k
  b.align d f g u v (e.iso e')

lemma launch : ∃ x, Tags d 0 x ∧ x.X = V.C.eta := by
  have t : ∃ u : On (r.rear eff) A X V.C.eta, d.Bearing 0 u := by
    change ∃ u : Handle _ _ (X.post V.C.eta.h), d.Bearing 0 u
    rw [DGCat.eta_h]
    exact ⟨d, d.here⟩
  obtain ⟨u, hu⟩ := t
  obtain ⟨i, hi⟩ := b.reading d (p := harbor L) (Lab.Access.id _) u
  exact ⟨i.cell, ⟨u, hu, hi⟩, rfl⟩

def Push (V : Venue L) (X : (Q.box (relief eff)).Rep V.C.Obj)
    (m : Mark V.C) (u : Tilt eff) (v : ι → ℝ) : Prop :=
  ∃ S : Streak V.C, Runs V S v ∧ u.Guides S X ∧ S.Hits m

lemma sail {m : Mark V.C} {u : Tilt eff} {v : ι → ℝ} (a : Push V X m u v)
    (h : Tags d w x) (g : Inlet V p x.X) :
    ∃ y, Tags d (w + u.off 1) y ∧ Inlet V (p.advance v 1) y.X ∧ ∃ f, Tack m x y f := by
  obtain ⟨S, k, guide, hit⟩ := a
  let T := trail S x.X
  have ok (t) : Inlet V (p.advance v t) (T.obj t) := by
    obtain ⟨_, be⟩ := b.berth.bench
    exact Lab.Access.comp g (access_on (k.access be t) p.obj p.good)
  have tr : (T.map (log X)).Tracks
      ((S.on X).map (preF (roll Q (relief.add eff w)))) := by
    obtain ⟨_, ⟨i, _⟩, _⟩ := h
    exact (trail_on S x.X X).trans (tracks S i)
  obtain ⟨e, he, l⟩ := d.bearings guide w tr
  obtain ⟨j, hj, hj'⟩ := b.ride d T p v ok e l
  have follows (t) : Tags d (w + u.off t) (j t).cell := ⟨_, he t, hj t⟩
  have g' : Inlet V (p.advance v 0) x.X := by
    have e : (p.advance v 0).obj = p.obj := funext fun _ => glide_zero ..
    unfold Inlet
    rw [e]
    exact g
  have f := follows 0
  rw [u.zero, add_zero] at f
  obtain ⟨i, qi⟩ := tags_align b d h f g' (ok 0)
  exact ⟨(j 1).cell, follows 1, ok 1, i.hom ≫ T.seg all,
    joint_comp qi (hj' all), trail_arr S hit _ i⟩

end Tug
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
