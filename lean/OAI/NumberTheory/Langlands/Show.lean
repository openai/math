module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.SeqMap
import OAI.NumberTheory.Langlands.DMapSummit

/-! # Seal UP hypotheses from displays into complete prices -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Cuts

open CategoryTheory

theorem compareLift {C : TriCat.{0}} (P : Cuts C) {p : ℝ}
    {A X B A' X' B' : C} {f : A ⟶ X} {g : X ⟶ B} {f' : A' ⟶ X'} {g' : X' ⟶ B'}
    (t : C.tri f g) (u : P.High p A) (d : P.Low p B)
    (t' : C.tri f' g') (u' : P.High p A') (d' : P.Low p B') (i : X ≅ X') :
    ∃ a : A ≅ A', f ≫ i.hom = a.hom ≫ f' := by
  obtain ⟨a,ha⟩ := P.lift t' d' u (f ≫ i.hom)
  obtain ⟨b,hb⟩ := P.lift t d u' (f' ≫ i.inv)
  refine ⟨⟨a,b,?_,?_⟩,ha.symm⟩
  · apply P.lift_ext t (P.low_mono d (by linarith)) u
    rw [Category.assoc,hb,← Category.assoc,ha]
    simp
  · apply P.lift_ext t' (P.low_mono d' (by linarith)) u'
    rw [Category.assoc,ha,← Category.assoc,hb]
    simp

end OAI.NumberTheory.Langlands.Cuts
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal

open CategoryTheory DG

variable {B : SealBase} {s : Seal B} {m : Mode}
  {D E : DGCat.{0}} [Stable D] [Stable E]
  {Q : B.I → Price D.triCat} {R : B.I → Price E.triCat}
  {r r' : ℝ}


theorem echo_of_bounded {F : Enh s.S D} (hQ : ∀ i, m.Complete (Q i))
    (h : ∀ i, (s.price i).MapBounded (Q i) F.h) :
    s.Echo m F where
  up u i _ b t := ((hQ i).direct u).isNull
    (Price.MassNull.map_bounded ⟨b.bounded,t⟩ (h i))
  down u i _ b t := ((hQ i).inverse u).isNull
    (Price.MassNull.map_bounded ⟨b.bounded,t⟩ (h i))

theorem echo_of_shows {F : s.S ⟶ D} (hQ : ∀ i, m.Complete (Q i))
    (h : ∀ i, F.Shows (s.price i) (Q i) r) :
    s.Echo m F.rep :=
  echo_of_bounded hQ fun i => (h i).bounded

theorem orth_of_shows {F G : s.S ⟶ D}
    (h : ∀ i, F.Shows (s.price i) (Q i) r) (k : ∀ i, G.Shows (s.price i) (Q i) r') :
    s.Orth F.rep G.rep :=
  fun i _ _ _ a b => (Q i).orth ((h i).high a) ((k i).low b)

theorem ready_of_shows (inh : Nonempty B.I) {p : D ⟶ E} {F : s.S ⟶ E}
    (hQ : ∀ i, m.Complete (Q i)) (hR : ∀ i, m.Complete (R i))
    (hp : ∀ i, p.Shows (Q i) (R i) r') (h : ∀ i, F.Shows (s.price i) (R i) r) :
    s.Ready m p.rep F.rep where
  conservative := (hp inh.some).reflectsIsomorphisms
  echo := echo_of_shows hR h
  cuts i _ _ _ c _ _ t a b y e := by
    obtain ⟨u,v,ty⟩ := ((Q i).cut c y).ext
    exact ⟨_,u,(R i).compareLift (p.exact ty) ((hp i).high ((Q i).cut c y).high)

      ((hp i).low ((Q i).cut c y).low) (F.exact t) ((h i).high a) ((h i).low b) e⟩
  up u i X a x e := by
    have b := (hp i).seq_iff.mp (Price.SeqSummit.iso ((h i).seq_iff.mpr a) e.some.symm)
    obtain ⟨y,f,c⟩ := ((hQ i).direct u).seqConv b
    obtain ⟨z,g,t⟩ := (seq ⤇ D).triCat.cone f
    exact ⟨_,_,_,_,t,c.isConst, ((hR i).direct u).isNull
      (((Price.seqConv_iff t).mp c).2.map_bounded (hp i).bounded)⟩
  down u i X a x e := by
    have b := (hp i).twr_iff.mp (Price.TwrSummit.iso ((h i).twr_iff.mpr a) e.some.symm)
    obtain ⟨y,f,c⟩ := ((hQ i).inverse u).twrConv b
    obtain ⟨z,g,t⟩ := (twr ⤇ D).triCat.cone f
    exact ⟨_,_,_,_,t,c.isConst, ((hR i).inverse u).isNull
      (((Price.twrConv_cone t).mp c).2.map_bounded (hp i).bounded)⟩


/-- An iso lifts when full and faithful on these two objects. -/
theorem liftIso {C D : Type*} [Category* C] [Category* D] (R : C ⥤ D) {x y : C}
    (xx : Function.Bijective (fun f : x ⟶ x => R.map f))
    (xy : Function.Bijective (fun f : x ⟶ y => R.map f))
    (yx : Function.Bijective (fun f : y ⟶ x => R.map f))
    (yy : Function.Bijective (fun f : y ⟶ y => R.map f))
    (i : R.obj x ≅ R.obj y) : ∃ j : x ≅ y, R.map j.hom = i.hom := by
  obtain ⟨f,hf⟩ := xy.2 i.hom
  obtain ⟨g,hg⟩ := yx.2 i.inv
  exact ⟨⟨f,g,xx.1 (by simp [hf,hg]), yy.1 (by simp [hf,hg])⟩,hf⟩

theorem Spec.iso (hs : s.Spec m) (hQ : ∀ i, m.Complete (Q i))
    {F G : s.S ⟶ D}
    (h : ∀ i, F.Shows (s.price i) (Q i) r) (k : ∀ i, G.Shows (s.price i) (Q i) r')
    (α : (s.restrict D).obj F.rep ≅ (s.restrict D).obj G.rep) :
    ∃ β : F.rep ≅ G.rep, (s.restrict D).map β.hom = α.hom := by
  have a := echo_of_shows hQ h
  have b := echo_of_shows hQ k
  exact liftIso _ (hs.bijective a a (orth_of_shows h h))

    (hs.bijective a b (orth_of_shows h k))
    (hs.bijective b a (orth_of_shows k h))
    (hs.bijective b b (orth_of_shows k k)) α

end OAI.NumberTheory.Langlands.LatticeModifications.Seal
