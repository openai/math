module

public import OAI.NumberTheory.Langlands.SageDescent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark

/-!
## Reading the incidence on a special fibre

A strict data version of the gear-filling in the exchange payload.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle}
variable (z : r.Hot) {m l l' : ℕ∞}

abbrev old (k : S.Fits m l) := S.voyage k z.i ((r.tip z.i).src z.h)
abbrev new (k' : r.dst.Fits m l') := r.dst.voyage k' z.i ((r.tip z.i).tgt z.h)

abbrev oldMap (k : S.Fits m l) :=
  S.voyageMap k z.i ((r.tip z.i).src z.h) rfl

abbrev newMap (k' : r.dst.Fits m l') :=
  r.dst.voyageMap k' z.i ((r.tip z.i).tgt z.h) (r.throttle m)

lemma roomOld (m : ℕ∞) :
    uAtlas.Room (z.a.pre ++ ([z.a.x,z.a.y] ++ z.a.post)) m (S.throttle m) :=
  S.voyageRoom z.i ((r.tip z.i).src z.h) rfl

lemma roomNew (m : ℕ∞) :
    uAtlas.Room (z.a.pre ++ ([z.a.y,z.a.x] ++ z.a.post)) m (S.throttle m) :=
  r.dst.voyageRoom z.i ((r.tip z.i).tgt z.h) (r.throttle m)

abbrev canal (m : ℕ∞) :=
  uGear R.p R.k R.σ z.a.pre [z.a.x,z.a.y] [z.a.y,z.a.x] z.a.post m

abbrev canalGD (m : ℕ∞) : GD (z.canal m) :=
  uGear.bottleGD R.p R.k R.σ (z.roomOld m) (z.roomNew m)

abbrev oar (m : ℕ∞) :=
  (uGear.equivariant_fst R.p R.k R.σ (z.roomOld m) (z.roomNew m)).map

abbrev rudder (m : ℕ∞) :=
  (uGear.equivariant_snd R.p R.k R.σ (z.roomOld m) (z.roomNew m)).map

abbrev inkStamp (hm : 0 < m) : EStamp (z.canalGD m) :=
  uGear.sepia R.p R.k R.σ (z.roomOld m) (z.roomNew m) hm z.a.ry

variable {X Y : Space R.k} {G : GD X}
  {p : Y ⟶ X} {f : X ⟶ S.atlas l} {f' : Y ⟶ r.dst.atlas l'}

structure Anthem
    (F : G.Map (S.gd l) f) (F' : (G.restrict p).Map (r.dst.gd l') f')
    (e : EStamp G) (k : S.Fits m l) (k' : r.dst.Fits m l') where
  map : X ⟶ z.canal m
  actor : G.Map (z.canalGD m) map
  fst : map ≫ uGear.fst .. = f ≫ z.old k
  fst_arr : actor.arr ≫ (z.oar m).arr = F.arr ≫ (z.oldMap k).arr
  snd : p ≫ map ≫ uGear.snd .. = f' ≫ z.new k'
  snd_arr : (G.restrictMap p).arr ≫ actor.arr ≫ (z.rudder m).arr =
    F'.arr ≫ (z.newMap k').arr
  equal : ((z.inkStamp k.pos).pull actor).Same e

theorem anthem (sur : ZarSurj p)
    {F : G.Map (S.gd l) f} {F' : (G.restrict p).Map (r.dst.gd l') f'}
    {e : EStamp G}
    (P : r.Payload z.h ((G.restrictMap p).trans F) F' (e.pull (G.restrictMap p)))
    (k : S.Fits m l) (k' : r.dst.Fits m l') :
    Nonempty (z.Anthem F F' e k k') := by
  obtain ⟨u,v,a,b,c,d,g⟩ := P.desc sur k k' rfl (r.throttle m)
  exact ⟨⟨u,v,a,b,c,d,g⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
