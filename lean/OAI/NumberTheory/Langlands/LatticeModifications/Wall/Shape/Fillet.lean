module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lace
public import OAI.NumberTheory.Langlands.AG.Blend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageSurvey
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.AG.GD.Composition
import OAI.NumberTheory.Langlands.LatticeModifications.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect

/-! # A page basis via the raw infinite matrices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open _root_.CategoryTheory AG Space EQC Profile.VertexData uGear

variable {R : Roster} {S : Shape R} {l m s : ℕ∞}
    (k : S.Fits m l) (i : R.I) (j : (S.profile i).Leg)
    {P Q w : List (Step R.n R.E)} {x y : Step R.n R.E}
    (hw : (S.profile i).word = w) (hs : S.throttle m = s)
    {h : uAtlas.Room (P ++ ([x,y] ++ Q)) m s}
    {h' : uAtlas.Room (P ++ ([y,x] ++ Q)) m s}
    {f : uGear R.p R.k R.σ P [x,y] [y,x] Q m ⟶ uAtlas R.p R.k R.σ w m}
    (D : (bottleGD R.p R.k R.σ h h').Map
      (uAtlas.action R.p R.k R.σ (S.voyageRoom i hw hs)).gd f)
    (t : Bool)

local notation "gearbox" => uGear R.p R.k R.σ P [x,y] [y,x] Q m
local notation "sheet" => uGear.page R.p R.k R.σ h h' k.pos t
local notation "sprig" => S.voyageMap k i hw hs
local notation "rooted" => pb (S.voyage k i hw) f

structure Stitch : Prop where
  leg : (S.profile i).word.get j = y
  rank : y.rank = 1
  legs (u : Bool) : bottleSeat R.p R.k R.σ P Q x y m t u =
    f ≫ returnLeg.path .. ≫ chain.vertex _ _ _ (post j u).val
  root {A} (a) : ((D.arr.app (A := A) a).val.1) = a.val.1


namespace Stitch
variable {i j hw hs D t} (b : Stitch i j hw hs D t)
    {A : R.Alg} [PerfectRing A R.p]

include b in
private theorem mint (z : rooted A) (v : S.atlas ⊤ A)
    (e : (S.forget le_top).app v = z.val.1) :
    ∃ u : Mint z.val.2 t, u.frame = lace i j v y.down := by
  obtain rfl := b.leg
  have eq (u) : sleeve z.val.2 t u = Lat.ofFrame (lace i j v u) := by
    change lat.lattice ((bottleSeat _ _ _ _ _ _ _ _ t u).app z.val.2 _) = _
    rw [b.legs,comp_app,←z.property,←e]
    exact lace_step ..
  refine ⟨⟨_, eq _, ?_⟩,rfl⟩
  rw [eq]
  exact silk_erase _ _ b.rank _


private def test (_ : Stitch i j hw hs D t) (z : rooted A) (s : (sheet).val.obj z.val.2) : Prop :=
  ∃ v, (S.forget le_top).app v = z.val.1 ∧
    ∃ u : Mint z.val.2 t, u.frame = lace i j v y.down ∧ s = u.seed

variable (one : 1 ≤ l)
local notation "tone" => GD.Char.pull (S.tinct i j (Step.factor y) (Step.down y)) (S.forgetMap one)

private lemma test_act {z z' : rooted A} {a c}
    (p : (S.gd l).Edge a z.val.1 z'.val.1)
    (q : (bottleGD R.p R.k R.σ h h').Edge c z.val.2 z'.val.2)
    (e : (sprig).arr.app a = D.arr.app c)
    {s s'} (u : test k b z s) (u' : test k b z' s') :
    (sheet).act q s = (tone).fn a • s' := by
  obtain rfl := b.leg
  obtain ⟨v,f,U,hU,rfl⟩ := u
  obtain ⟨v',f',V,hV,rfl⟩ := u'
  rw [← f, ← f'] at p
  obtain ⟨g,B,m,t,h⟩ := lace_ticket k i j hw hs b.rank one p
  rw [←hU,←hV] at t
  unfold printLace at m
  rw [e,b.root] at m
  exact (U.act_seed _ _ _ V q m t).trans (congrArg (· • V.seed) h.symm)

private lemma test_uniq (z : rooted A) : ∃! s, test k b z s := by
  have one : 1 ≤ l := by simpa using Order.succ_le_of_lt k.right_pos
  obtain ⟨v,e⟩ := S.up_slot k.right_pos z.val.1
  obtain ⟨u,h⟩ := mint k b z v e
  have hu : test k b z u.seed := ⟨v,e,u,h,rfl⟩
  refine ⟨u.seed, hu, fun s hs => ?_⟩
  apply ((sheet).act_bij (GD.edge_id _ _)).1
  have t {s} (hs : test k b z s) := test_act k b one
    (GD.edge_id _ _) (GD.edge_id _ _) (by rw [GD.Map.map_id,GD.Map.map_id,z.property]) hs hu
  exact (t hs).trans (t hu).symm

private def dye : Dye sprig D tone sheet R.p where
  test := test k b
  witness := test_uniq k b
  transport a _ _ := test_act k b one ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ a.property
  bij := by
    rintro _ _ z _ ⟨_,_,u,_,rfl⟩
    exact u.bij b.rank
  natural := by
    rintro A B _ _ φ z _ ⟨v,e,u,hu,rfl⟩
    have h : (S.forget le_top).app ((S.atlas ⊤).map φ v) =
        ((rooted).map φ z).val.1 := by rw [Hom.naturality,e]; rfl
    obtain ⟨w,hw⟩ := mint k b _ _ h
    exact ⟨_,h,w,hw,u.map_seed _ _ _ φ rfl w (by rw [hw,hu,map_lace])⟩

include b in
theorem fillet :
    ∃ g : Blend sprig D tone sheet,
      ∀ {A : R.Alg} [PerfectRing A R.p] (v : S.atlas ⊤ A) (z : gearbox A)
        (e : (S.voyage k i hw).app ((S.forget le_top).app v) = f.app z),
        ∃ u : Mint z t, u.frame = lace i j v y.down ∧ g.sec.eval ⟨(_,z),e⟩ = u.seed := by
  obtain ⟨g,hg⟩ := (dye k b one).blend
  refine ⟨g,fun v z e => ?_⟩
  obtain ⟨u,h⟩ := mint k b ⟨(_,z),e⟩ v rfl
  exact ⟨u,h,(test_uniq k b _).unique (hg _) ⟨v,rfl,u,h,rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Stitch
