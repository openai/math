module

public import OAI.NumberTheory.Langlands.Voyage
public import OAI.NumberTheory.Langlands.SageDab
public import OAI.NumberTheory.Langlands.LatticeModifications.Rattle

/-!
## Diagram passed along an exchange on special fibres

One hot slot at a time, a map to the gear together with identification of
the stamp pulled from its bottle section.
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG

variable {R : Roster} {S : Shape R} (r : S.Rattle)
    {i : R.I} {a : TipData R.n R.E}

lemma throttle (m : ℕ∞) : r.dst.throttle m = S.throttle m := by
  unfold Shape.throttle Shape.buffer
  have e : (fun i => (r.dst.profile i).word.length) = fun i => (S.profile i).word.length :=
    funext fun i => (r.tip i).perm_word.length_eq.symm
  rw [e]

structure Payload (h : (r.tip i).info = some a)
    {X : Space R.k} {G : GD X} {l l' : ℕ∞}
    {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}
    (F : G.Map (S.gd l) f) (F' : G.Map (r.dst.gd l') f') (e : EStamp G) : Prop where
  aux {m} (k : S.Fits m l) (k' : r.dst.Fits m l') :
    f ≫ S.trimmings k = f' ≫ r.dst.trimmings k'
  gear {m s} (k : S.Fits m l) (k' : r.dst.Fits m l')
      (hs : S.throttle m = s) (hs' : r.dst.throttle m = s) :
    let r₁ : uAtlas.Room (a.pre ++ ([a.x,a.y] ++ a.post)) m s :=
      S.voyageRoom i ((r.tip i).src h) hs
    let r₂ : uAtlas.Room (a.pre ++ ([a.y,a.x] ++ a.post)) m s :=
      r.dst.voyageRoom i ((r.tip i).tgt h) hs'
    ∃ z, ∃ Z : G.Map (uGear.bottleGD R.p R.k R.σ r₁ r₂) z,
      z ≫ uGear.fst .. = f ≫ S.voyage k i ((r.tip i).src h) ∧
      Z.arr ≫ (uGear.equivariant_fst R.p R.k R.σ r₁ r₂).map.arr =
        F.arr ≫ (S.voyageMap k i ((r.tip i).src h) hs).arr ∧
      z ≫ uGear.snd .. = f' ≫ r.dst.voyage k' i ((r.tip i).tgt h) ∧
      Z.arr ≫ (uGear.equivariant_snd R.p R.k R.σ r₁ r₂).map.arr =
        F'.arr ≫ (r.dst.voyageMap k' i ((r.tip i).tgt h) hs').arr ∧
      ((uGear.sepia R.p R.k R.σ r₁ r₂ k.pos a.ry).pull Z).Same e

variable {r} {h : (r.tip i).info = some a}
    {X Y : Space R.k} {G : GD X} {H : GD Y} {l l' : ℕ∞}
    {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}
    {F : G.Map (S.gd l) f} {F' : G.Map (r.dst.gd l') f'}
    {e : EStamp G}

lemma Payload.pre (hP : r.Payload h F F' e) {b : Y ⟶ X} (B : H.Map G b) :
    r.Payload h (B.trans F) (B.trans F') (e.pull B) where
  aux k k' := congrArg (b ≫ ·) (hP.aux k k')
  gear k k' hs hs' := by
    obtain ⟨z,Z,l,j,r,t,u⟩ := hP.gear k k' hs hs'
    exact ⟨_, B.trans Z, congrArg (b ≫ ·) l, congrArg (B.arr ≫ ·) j,
      congrArg (b ≫ ·) r, congrArg (B.arr ≫ ·) t, u.pull B⟩

lemma Payload.congr (hP : r.Payload h F F' e)
    {g g'} {K : G.Map (S.gd l) g} {K' : G.Map (r.dst.gd l') g'} {e' : EStamp G}
    (left : F.arr = K.arr) (right : F'.arr = K'.arr) (se : e.Same e') :
    r.Payload h K K' e' := by
  obtain rfl := GD.sameObj left
  obtain rfl := GD.sameObj right
  refine ⟨fun k k' => hP.aux k k', fun k k' hs hs' => ?_⟩
  obtain ⟨z,Z,L,j,R,t,u⟩ := hP.gear k k' hs hs'
  exact ⟨_, Z, L, left ▸ j, R, right ▸ t, u.trans se⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
