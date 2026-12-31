module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Payload
public import OAI.NumberTheory.Langlands.AG.SpaceZariski
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
import OAI.NumberTheory.Langlands.AG.GD.Action.Drape
import OAI.NumberTheory.Langlands.AG.EQCDescent
import OAI.NumberTheory.Langlands.LatticeModifications.AtlasStandard
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-! ## The exchange payload along a cover -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.EStamp

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X}
    {u v : EStamp G} {p : Y ⟶ X}

lemma Same.of_cover (sur : ZarSurj p)
    (h : (u.pull (G.restrictMap p)).Same (v.pull (G.restrictMap p))) :
    u.Same v := by
  let F := EQC.pull (G.restrictMap p)
  have := (G.ff_restrict p).pull_isEquivalence sur.fpqc
  obtain ⟨i,e⟩ := h
  change F.obj u.L.sheaf ≅ F.obj v.L.sheaf at i
  refine ⟨F.preimageIso i, F.map_injective ?_⟩
  rw [F.map_comp,show F.map (F.preimageIso i).hom = i.hom from F.map_preimage i.hom]
  exact e

end OAI.NumberTheory.Langlands.AG.EStamp

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Payload
open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle}
    {i : R.I} {a : TipData R.n R.E}
    {h : (r.tip i).info = some a}
    {X Y : Space R.k} {G : GD X} {l l' : ℕ∞}
    {p : Y ⟶ X} {f : X ⟶ S.atlas l} {f' : Y ⟶ r.dst.atlas l'}
    {F : G.Map (S.gd l) f} {F' : (G.restrict p).Map (r.dst.gd l') f'}
    {e : EStamp G}

lemma desc (sur : ZarSurj p)
    (P : r.Payload h ((G.restrictMap p).trans F) F' (e.pull (G.restrictMap p)))
    {m s} (k : S.Fits m l) (k' : r.dst.Fits m l')
    (hs : S.throttle m = s) (hs' : r.dst.throttle m = s) :
    let r₁ : uAtlas.Room (a.pre ++ ([a.x,a.y] ++ a.post)) m s :=
      S.voyageRoom i ((r.tip i).src h) hs
    let r₂ : uAtlas.Room (a.pre ++ ([a.y,a.x] ++ a.post)) m s :=
      r.dst.voyageRoom i ((r.tip i).tgt h) hs'
    ∃ z, ∃ Z : G.Map (uGear.bottleGD R.p R.k R.σ r₁ r₂) z,
      z ≫ uGear.fst .. = f ≫ S.voyage k i ((r.tip i).src h) ∧
      Z.arr ≫ (uGear.equivariant_fst R.p R.k R.σ r₁ r₂).map.arr =
        F.arr ≫ (S.voyageMap k i ((r.tip i).src h) hs).arr ∧
      p ≫ z ≫ uGear.snd .. = f' ≫ r.dst.voyage k' i ((r.tip i).tgt h) ∧
      (G.restrictMap p).arr ≫ Z.arr ≫ (uGear.equivariant_snd R.p R.k R.σ r₁ r₂).map.arr =
        F'.arr ≫ (r.dst.voyageMap k' i ((r.tip i).tgt h) hs').arr ∧
      ((uGear.sepia R.p R.k R.σ r₁ r₂ k.pos a.ry).pull Z).Same e := by
  intro r₁ r₂
  have : Zariski (pair R.p R.k [a.x,a.y] [a.y,a.x]) := by unfold pair; infer_instance
  have : Zariski (_root_.OAI.NumberTheory.Langlands.LatticeModifications.gear R.p R.k a.pre [a.x,a.y] [a.y,a.x] a.post) := by
    unfold _root_.OAI.NumberTheory.Langlands.LatticeModifications.gear; infer_instance
  have : Zariski (uGear R.p R.k R.σ a.pre [a.x,a.y] [a.y,a.x] a.post m) := by
    unfold uGear; infer_instance
  obtain ⟨g,n,c,d,c',d',se⟩ := P.gear k k' hs hs'
  obtain ⟨z,Z,u,c0,w,d0⟩ := (uGear.equivariant_fst R.p R.k R.σ r₁ r₂).desc
    (F.trans (S.voyageMap k i ((r.tip i).src h) hs)) sur n c d
  subst g
  have un : (G.restrictMap p).trans Z = n := by
    suffices ∀ x y : (G.restrict p).Map (uGear.bottleGD R.p R.k R.σ r₁ r₂) (p ≫ z),
        x.arr = y.arr → x = y by exact this _ _ w
    rintro ⟨x⟩ ⟨y⟩ h
    cases h
    rfl
  subst n
  exact ⟨z,Z,c0,d0,c',d',EStamp.Same.of_cover sur se⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Payload
