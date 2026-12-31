module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Bow.Shine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Frost
public import OAI.NumberTheory.Langlands.AG.MiniEtale
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
import OAI.NumberTheory.Langlands.AG.SpaceOpen

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


open Space Shape

namespace Clasp

open Langlands


section
variable {k : Type} [Field k] {X Y Z W : Space k}

private lemma surj_pb (f : X ⟶ Y) (g : Z ⟶ Y) (hs : Function.Surjective (ptMap f)) :
    Function.Surjective (ptMap (pb.snd f g)) := by
  intro z
  obtain ⟨x,e⟩ := hs (ptMap g z)
  obtain ⟨w,-,p⟩ := (pb.isPullback ..).exists_pt x z e
  exact ⟨w,p⟩

private lemma iso_chart {f : X ⟶ Y} [Mono f] (r : RelFpqc f)
    (surj : Function.Surjective (ptMap f)) (u : Z ⟶ X) (s : Function.Surjective (ptMap u))
    (h : Etale (u ≫ f)) : IsIso f := by
  have su : Function.Surjective (ptMap (u ≫ f)) := by
    rw [show ptMap (u ≫ f) = ptMap f ∘ ptMap u from funext fun _ => ptMap_comp ..]
    exact surj.comp s
  have hs := h.smooth
  have j : FpqcJoint (fun _ : Unit => u ≫ f) :=
    .of_flat_lfp (fun _ => hs.flat) (fun _ => hs.locallyFinitePresentation)
      (fun y => ⟨(),su y⟩)
  exact r.isIso fun _ y => (j y).mono fun φ ⟨_,x,e⟩ => ⟨u.app x,e⟩

private lemma mini_iso [ChartedAPI k] {f : X ⟶ Y} {g : Z ⟶ Y}
    (hx : Charted X) (hy : Charted Y) (h : MiniEtale f)
    {w : W ⟶ pb f g} (o : OpenImm w) [Mono (w ≫ pb.snd ..)]
    (surj : Function.Surjective (ptMap (w ≫ pb.snd ..))) :
    IsIso (w ≫ pb.snd ..) := by
  obtain ⟨_,u,hu,s⟩ := hx.atlas
  let v := pb.snd u (pb.fst f g)
  have := hx.fpqcSheaf; have := hy.fpqcSheaf
  apply iso_chart (o.relFpqc.comp ((relFpqc f).base (pb.isPullback ..))) surj
    (pb.snd v w) (surj_pb _ _ (surj_pb _ _ s))
  rw [← Category.assoc,← (pb.isPullback ..).w,Category.assoc]
  exact ChartedAPI.etale_comp (o.pb_fst v).etale
    (ChartedAPI.etale_base (h hu).etale
      ((pb.isPullback u _).paste_vert (pb.isPullback f g)))

end


namespace Bow
variable [Gutters R] {c : Clasp S} {D : Setting R} {O : Screen D S}
    {e : (O.level : ℕ∞) ≤ c.l} {δ : D.Stone}
    (h : c.Bow) (diag : OpenImm (diagonal O.spBase)) (cold : c.Frost O c.U)
    {P : Prism R.k}

private abbrev spot (c : Clasp S) (O : Screen D S) (e : (O.level : ℕ∞) ≤ c.l)
    (δ : D.Stone) := (c.markedSpace O e).onSet (c.locus O e δ)

private abbrev starF (c : Clasp S) (O : Screen D S) (e : (O.level : ℕ∞) ≤ c.l)
    (δ : D.Stone) : (spot c O e δ).space ⟶ c.Z :=
  (spot c O e δ).ι ≫ pb.snd ..

include h

private lemma star_pt : Function.Surjective (ptMap (starF c O e δ)) := by
  intro p
  obtain ⟨P,z,rfl⟩ := Prism.of_point p
  obtain ⟨x,u⟩ := Gutters.rise (c.f.app z)
  obtain ⟨Q,φ,i,-,r⟩ := h.glimpse x z u
  let y : c.markedSpace O e Q.R := ⟨(O.reading.pick i δ,c.Z.map φ z),by
    change O.spBase.app (O.reading.pick i δ) = (S.forget e).app (c.f.app (c.Z.map φ z))
    rw [O.reading.base, ← h.low r, S.forget_forget]⟩
  refine ⟨point ⟨y,?_⟩ Q.star,?_⟩
  · intro p
    rw [Q.star_eq p]
    exact ⟨Q,y,i,δ,⟨h.low r,r,fun _ _ _ => Iff.rfl,rfl⟩,rfl⟩
  · erw [ptMap_point]
    change point (c.Z.map φ z) _ = _
    rw [point_map,P.star_eq (primeMap φ Q.star)]

include diag cold

private lemma star_eq (y : (spot c O e δ).space P.R) {i} (r : c.rel P i y.1.1.2) :
    y.1.1.1 = O.reading.pick i δ := by
  obtain ⟨d,m,u⟩ := h.shines diag (y.2 _) r
  exact u.symm.trans (cold P r m)

private lemma star_beam (y w : (spot c O e δ).space P.R) (s : y.1.1.2 = w.1.1.2) :
    y.1.1.1 = w.1.1.1 := by
  obtain ⟨x,u⟩ := Gutters.rise (c.f.app y.1.1.2)
  obtain ⟨Q,φ,i,-,r⟩ := h.glimpse x _ u
  refine Clear.reflects_beam diag φ (by rw [y.1.2,w.1.2,s]) ?_
  exact (h.star_eq diag cold ((spot ..).space.map φ y) r).trans
    (h.star_eq diag cold ((spot ..).space.map φ w) (by rw [s] at r; exact r)).symm

private lemma star_mono : Mono (starF c O e δ) where
  right_cancellation := by
    intro X a b eq
    have s {A} (t : X A) : (a.app t).1.1.2 = (b.app t).1.1.2 :=
      congrArg (fun j => Space.Hom.app j t) eq
    let i := (spot c O e δ).ι ≫ pb.fst ..
    have w : a ≫ i = b ≫ i := by
      refine Clear.ext diag ?_ (fun P t => h.star_beam diag cold _ _ (s t))
      intro A t
      exact (a.app t).1.2.trans ((congrArg _ (s t)).trans (b.app t).1.2.symm)
    ext A t : 2
    exact Subtype.ext (Subtype.ext (Prod.ext
      (congrArg (fun j => Space.Hom.app j t) w) (s t)))

lemma singleton [ChartedAPI R.k]
    (taut : c.Taut O e)
    (hy : Charted (S.atlas O.level))
    (hx : Charted O.sp) (m : MiniEtale O.spBase) :
    c.Singleton O e := by
  intro δ
  have iso : IsIso (starF c O e δ) := by
    have : Mono (starF c O e δ) := h.star_mono diag cold
    have o := openImm_onSet (taut.isOpen δ)
    exact mini_iso hx hy m o h.star_pt
  let j := asIso (starF c O e δ)
  let p := j.inv ≫ (spot ..).ι ≫ pb.fst ..
  have graph {A} (z : c.Z A) :
      ∃ y : (spot c O e δ).space A, p.app z = y.1.1.1 ∧ y.1.1.2 = z :=
    ⟨_,rfl,hom_inv_app j z⟩
  have over {A} (z : c.Z A) :
      O.spBase.app (p.app z) = (S.forget e).app (c.f.app z) := by
    obtain ⟨y,a,rfl⟩ := graph z
    rw [a]; exact y.1.2
  have force {A} (y : c.markedSpace O e A) (m : ∀ t, point y t ∈ c.locus O e δ) :
      p.app y.1.2 = y.1.1 :=
    congrArg (fun v => v.1.1.1) (inv_hom_app j ⟨y,m⟩)
  refine ⟨p, ?_, ?_, ?_⟩
  · ext A z : 2; exact over z
  · intro A v z q ha
    let w : c.markedSpace O e A :=
      ⟨(O.spAct.act _ _ ha,c.act.act v z q), by
        change O.spBase.app (O.spAct.act (Actor.lower e v.actor) (p.app z) ha) =
          (S.forget e).app (c.f.app (c.act.act v z q))
        calc
          _ = (v.fits.lower e).act (O.spBase.app (p.app z)) := O.base_lift ..
          _ = _ := by rw [over, ← v.fits.forget_act, c.act.app_act, ← q]; rfl⟩
    refine force w ?_
    intro t
    obtain ⟨y,g,rfl⟩ := graph z
    exact taut.stable δ y.1 w v (v.fits.lower _) (O.spAct.act_congr rfl g.symm) q rfl t (y.2 t)
  · intro A y
    refine ⟨fun t => ?_, force y⟩
    obtain ⟨w,s,r⟩ := graph y.1.2
    have e : w.1 = y := Subtype.ext (Prod.ext (s.symm.trans t) r)
    exact e ▸ w.2

end Bow
end Clasp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
