module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Weir
import OAI.NumberTheory.Langlands.Dock

/-!
# Both flags show through
-/

public section
open CategoryTheory hiding pi prod
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space GD

variable {R : Roster} {S : Shape R} {r : S.Rattle}

namespace Rattle
section
variable {m l l' : ℕ∞} (k : S.Fits m l) (k' : r.dst.Fits m l')
    (i : R.I) (h : (r.tip i).info = none)

private lemma ice {A : R.Alg} [PerfectRing A R.p] {x : S.atlas ⊤ A} {y : r.dst.atlas ⊤ A}
    (j : r.Joins 0 x y) :
    (S.voyage k i rfl).app ((S.forget le_top).app x) =
      (r.dst.voyage k' i (r.iced i h)).app ((r.dst.forget le_top).app y) := by
  have p := S.survey k i rfl x
  have q := r.dst.survey k' i (r.iced i h) y
  refine returnLeg.ext (p.base.trans q.base.symm) (Path.ext_of_le fun n hn => ?_)
    (by rw [p.clutch,q.clutch,p.base,q.base,j.trip])
  let v := (⟨n, Nat.lt_succ_of_le hn⟩ : (S.profile i).Vertex)
  exact (p.vertex v).trans ((j.station i v ((r.tip i).keeps_none h _)).trans
    (q.vertex _).symm)


lemma Paint.ice_arr {X : Space R.k} {G : GD X}
    {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}
    {F : G.Map (S.gd l) f} {F' : G.Map (r.dst.gd l') f'} {e : EStamp G}
    {i' a} {z : (r.tip i').info = some a}
    (t : r.Paint z F F' e) :
    F.arr ≫ (S.voyageMap k i rfl rfl).arr =
      F'.arr ≫ (r.dst.voyageMap k' i (r.iced i h) (r.throttle m)).arr := by
  have h₀ : f ≫ S.voyage k i rfl = f' ≫ r.dst.voyage k' i (r.iced i h) :=
    Space.hom_ext fun _ x => by
      obtain ⟨b,b',p,q,j⟩ := t.swatch x
      rw [comp_app,comp_app,←p,←q,Hom.naturality,Hom.naturality,ice k k' i h j]
  exact Space.hom_ext fun _ b => Subtype.ext (Prod.ext
    (launch_core k k' rfl (r.iced i h) rfl (r.throttle m) _ _ ((t.rivets b).close i))
    (((F.trans (S.voyageMap k i rfl rfl)).src b).trans
      (by rw [h₀]; exact
        ((F'.trans (r.dst.voyageMap k' i (r.iced i h) (r.throttle m))).src b).symm)))

end
end Rattle

section
variable {m : ℕ∞} {X : Space R.k} {G : GD X}
    {f g : X ⟶ S.trim m}
    {F : G.Map (S.street m) f} {H : G.Map (S.street m) g}

private def MatchPort (F : G.Map (S.street m) f) (H : G.Map (S.street m) g) (i : R.I) :=
  F.arr ≫ (S.chutePipe m i rfl rfl).arr = H.arr ≫ (S.chutePipe m i rfl rfl).arr

private lemma matchPort {i : R.I} {w s} (hw : (S.profile i).word = w) (hs : S.throttle = s)
    (h : F.arr ≫ (S.chutePipe m i hw hs).arr = H.arr ≫ (S.chutePipe m i hw hs).arr) :
    MatchPort F H i := by
  subst w s; exact h


private lemma allPorts (h : ∀ i, MatchPort F H i)
    (aux : f ≫ S.seat m ≫ prod.snd = g ≫ S.seat m ≫ prod.snd) : F.arr = H.arr := by
  have : f = g := S.seat_ext (S.hall_ext
    (fun i => GD.sameObj (F := F.trans (S.chutePipe m i rfl rfl))
      (F' := H.trans (S.chutePipe m i rfl rfl)) (h i))
    aux)
  subst g
  refine Space.hom_ext fun _ x => S.street_ext (by rw [F.src,H.src]) (funext fun i => ?_)
  have e := h i; unfold MatchPort at e
  exact congrArg (fun a => (a.app x).val.1) e

end

namespace Rattle.Roll.Wake
variable {l l' m : ℕ} {k : S.Fits m l}
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {p : r.Roll A M B l l'}
  {e : r.Hot → EStamp M.gd} {k' : r.dst.Fits m l'}
  (w : p.Wake e k k')

lemma blend (lit : p.Lit e) [Nonempty r.Hot] :
    w.exit.arr = p.right.arr ≫ (r.dst.bridgeMap k').arr := by
  have t := lit.seeded (Classical.ofNonempty)
  refine allPorts (H := p.right.trans (r.dst.bridgeMap k')) (fun i => ?_) (t.accents k k')
  cases h : (r.tip i).info with
  | none =>
    refine matchPort (r.iced i h) r.levels ?_
    rw [w.chill i h, t.ice_arr k k' i h]
    exact p.right.arr ≫= (bridgeSlot k' i (r.iced i h) r.levels).symm
  | some _ =>
    let z : r.Hot := ⟨i,_,h⟩
    refine matchPort (i := z.i) z.finish r.levels ?_
    rw [w.boil z]
    exact p.right.arr ≫= (bridgeSlot k' _ z.finish r.levels).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
