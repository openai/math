module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe.Fan
public import OAI.NumberTheory.Langlands.AG.RatFin

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l]
  {X : Space R.k} {f : X ⟶ S.atlas l}

public structure Wheel (f : X ⟶ S.atlas l)
    (b : Badge S (baseAlg R.k)) (x : X (baseAlg R.k)) where
  a : prod X (S.loft l) ⟶ X
  pb : IsPullback prod.snd a (toPt _) (toPt _)
  zero : prod.lift (𝟙 X) (toPt X ≫ S.loftOrigin l) ≫ a = 𝟙 X
  g : S.loft l ⟶ X
  trace : g = prod.lift (toPt _ ≫ spot x) (𝟙 _) ≫ a
  commute (A : R.Alg) (v : S.loft l A) :
    f.app (g.app v) = ((b.map (fromBase A)).act _ (wing_fits ⊤ v)).low l
  origin : S.loftOrigin l ≫ g = spot x
  y : S.FullMat (baseAlg R.k)
  circle : g ≫ f ≫ wing (f.app x) = spanWing l y

variable (P : Reframe.Raw S l X)

noncomputable def edit : prod X (S.loft l) ⟶ X where
  app t := P.recover t.2 t.1
  naturality φ t := by
    erw [Reframe.recover,Reframe.recover,P.map_act]
    exact P.act_congr (map_wingActor ..).symm rfl
public lemma wheel_recover (hf : P.Equivariant (S.atlasAct l) f)
    {b : Badge S (baseAlg R.k)} {x : X (baseAlg R.k)} (hx : b.low l = f.app x) :
    ∃ w : Wheel f b x, ∀ (A : R.Alg) (v : S.loft l A),
      w.g.app v = P.recover v (X.map (fromBase A) x) := by
  obtain ⟨y,ey⟩ : ∃ y, f.app x = jet l y := ⟨_, (Increment.turn_decode _).symm⟩
  have inv (A : R.Alg) (v : S.loft l A) (u z : X A) :
      (edit P).app (u,v) = z ↔ (P.fan l (𝟙 X)).app (z,v) = u :=
    (eq_comm (b := z)).trans (P.fan_eq (𝟙 X) (z,v) u).symm
  have zero (A : R.Alg) (u : X A) : (edit P).app (u,(S.loftOrigin l).app ()) = u := by
    apply (inv ..).mpr
    have e := P.fan_origin (m:=l) (𝟙 X) (𝟙 X)
    exact congrArg (fun g => g.app u) e
  let g := prod.lift (toPt (S.loft l) ≫ spot x) (𝟙 _) ≫ edit P
  have eg (A : R.Alg) (v : S.loft l A) :
      f.app (g.app v) =
        (S.atlasAct l).recover v ((S.atlas l).map (fromBase A) (f.app x)) := by
    change f.app (P.recover v (X.map (fromBase A) x)) = _
    rw [hf.recover,f.naturality]
  refine ⟨⟨edit P,?_,hom_ext (fun A u => zero _ _),g,rfl,?_,?_,y,?_⟩,fun _ _ => rfl⟩
  · apply isPullback_of_app
    · exact Subsingleton.elim ..
    · rintro A ⟨u,v⟩ ⟨u',v'⟩ (e : v = v') h
      subst v'
      exact Prod.ext (((inv ..).mp h).symm.trans ((inv ..).mp rfl)) rfl
    · exact fun A v z _ => ⟨(_,v),rfl,(inv ..).mpr rfl⟩
  · intro A v
    rw [eg, ← hx, Badge.low_act, Badge.low_map]
    exact (S.atlasAct _).act_congr (Reframe.lower_wingActor ..).symm rfl
  · refine hom_ext fun A _ => zero _ _
  · have e : g ≫ f = flight l l y l := by
      refine hom_ext fun A v => ?_
      rw [comp_app,eg,ey,map_jet,flight_act]
      rfl
    rw [← Category.assoc,e,ey]
    rfl

public lemma wheel (hf : P.Equivariant (S.atlasAct l) f)
    {b : Badge S (baseAlg R.k)} {x : X (baseAlg R.k)} (hx : b.low l = f.app x) :
    Nonempty (Wheel f b x) :=
  (wheel_recover P hf hx).elim fun w _ => ⟨w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
