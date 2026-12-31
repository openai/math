module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film.Kindling
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Glow
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Film criterion yields eventual PEff

Variant for arbitrary special stages.
As in `Film` we mirror some code here instead of changing Warden.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke

open _root_.CategoryTheory AG Space GD
variable {R : Roster} {S : Shape R} {D : Setting R}

section

open Rain
variable (c : Clasp S)
open Shape

variable (Y : Film D S) (j : (c.l : ℕ∞) ≤ Y.O.level)

abbrev nest :=
  c.stage.pull (Y.Y.equivariant_base.trans (S.equivariant_forget j))

def shell : (nest c Y j).space ⟶ c.site Y.screen j :=
  pb.lift ((nest c Y j).map ≫ Y.Y.map) _ (pb.condition ..).symm

variable {X Y : Film D S}
  (h : (X.O.level : ℕ∞) ≤ c.l) (j : (c.l : ℕ∞) ≤ Y.O.level)
  (a : Walk X Y)

def lend : (nest c Y j).space ⟶ (X.hearth c h).space :=
  pb.lift ((nest c Y j).map ≫ a.special.map) (pb.fst ..) (by
    ext T y
    change X.O.spBase.app ((a.special.map ≫ X.Y.map).app y.1.2) =
      (S.forget h).app (c.f.app y.1.1)
    rw [a.special.over,y.2]
    exact (a.layer.base _).trans (S.forget_forget _ j h).symm)

lemma lend_equivariant :
    (nest c Y j).act.Equivariant (X.hearth c h).act (lend c h j a) where
  le := j
  inputs y := Y.Y.equivariant_base.inputs y.1.2
  action b y hb := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact (a.special.equivariant.action b y.1.2 hb).trans
      (X.Y.act.act_congr (Actor.lower_lower _ _ _).symm rfl)

def lendMap : (nest c Y j).gd.Map (X.hearth c h).gd (lend c h j a) :=
  (lend_equivariant c h j a).map

lemma pull_lend (L : EPicR X.Y.gd) :
    EPicR.pull (lendMap c h j a) (EPicR.pull (X.leaveMap c h) L) =
      EPicR.pull (nest c Y j).gdMap (EPicR.pull a.special.gdMap L) := by
  change EPicR.pull (lendMap c h j a) (EPicR.pull (X.leaveMap c h) L) =
    EPicR.pull (nest c Y j).equivariant.map (EPicR.pull a.special.equivariant.map L)
  rw [← EPicR.pull_comp, ← EPicR.pull_comp, lendMap, Film.leaveMap,
    ← Reframe.Equivariant.gd_trans]
  erw [← Reframe.Equivariant.gd_trans]
  rfl

variable {c h j a} (t : c.Amber X.screen Y.screen j a.layer)

set_option backward.isDefEq.respectTransparency.types false in
lemma warm (δ) :
    (nest c Y j).gd.Stable {y | t.color (ptMap (shell c Y _) y) = δ} := by
  intro z
  obtain ⟨P,⟨y,b,hb⟩,rfl⟩ := Prism.of_point z
  simp only [Set.mem_ofPred,ptMap_point]
  have hb0 : b.Fits 0 := by
    change b.Fits ((S.zeroInput _).app (Y.Y.base.app y.1.2))
    rw [Y.Y.equivariant_base.inputs]
    exact hb
  apply (congrArg (· = δ) _).to_iff
  symm
  exact t.act _ _ b hb0 ⟨_,_,hb0.lower _⟩ rfl (Y.Y.equivariant.act b _ hb).symm rfl rfl _

variable (h)
lemma flash (P : Prism R.k) (y : (nest c Y j).space P.R)
    (x : S.atlas ⊤ P.R)
    (e : (S.forget le_top).app x = Y.Y.base.app y.1.2) :
    ptMap (lend c h j a) (point y P.star) ∈
      X.key c h (rainBasic P x) (t.color (ptMap (shell c Y _) (point y P.star))) := by
  let z := (X.wall c h).app ((lend c h j a).app y)
  obtain ⟨Q,f,i,d,g,r,hue,u⟩ := t.hit P x ((shell c Y j).app y) e
  rw [Film.key, Set.mem_preimage, ptMap_point, ptMap_point, ptMap_point]
  refine ⟨Q,(c.markedSpace X.screen h).map f z,i,d,⟨?_,r,hue,?_⟩,?_,by rw [g,rainBasic_map]⟩
  · rw [g, Hom.naturality]
    change _ = c.f.app (c.Z.map f y.1.1)
    rw [Hom.naturality,← show _ = c.f.app y.1.1 from y.2.symm,← S.forget_forget x le_top j,e]
    rfl
  · rw [u]
    exact congrArg (X.O.sp.map f) (congrArg (fun k => k.app y.1.2) a.special.over.symm)
  · rw [point_map,P.star_eq (primeMap f Q.star)]

def Round (Y : Film D S) (p : Y.Y.space.Pt) (B : Set R.I) :=
  ∃ (P : Prism R.k) (y : Y.Y.space P.R) (x : S.atlas ⊤ P.R),
    point y P.star = p ∧ (S.forget le_top).app x = Y.Y.base.app y ∧ rainBasic P x = B

lemma exists_round (p) : ∃ B, Round Y p B := by
  obtain ⟨P,y,rfl⟩ := Prism.of_point p
  obtain ⟨x,e⟩ := S.climb le_top (Y.Y.base.app y)
  exact ⟨_,P,y,x,rfl,e,rfl⟩

variable {B : Set R.I}

lemma range_nest (f : c.Firm B) {p} (hp : Round Y p B) :
    p ∈ Set.range (ptMap (nest c Y j).map) := by
  obtain ⟨P,y,x,rfl,e,rfl⟩ := hp
  obtain ⟨Q,φ,z,hz⟩ := f.cover P x (le_refl _)
  refine ⟨point (X := (nest c Y j).space) ⟨(z,Y.Y.space.map φ y),?_⟩ Q.star, ?_⟩
  · change c.f.app z = (S.forget j).app (Y.Y.base.app _)
    rw [← hz,Hom.naturality,← S.forget_forget x le_top j,e]
    simp only [Hom.naturality]
  · erw [ptMap_point]
    exact (point_map _ y _).trans (by rw [P.star_eq (primeMap φ Q.star)])

lemma litKey {y} (hy : Round Y (ptMap (nest c Y j).map y) B) :
    ptMap (lend c h j a) y ∈ X.key c h B (t.color (ptMap (shell c Y _) y)) := by
  obtain ⟨Q,y,rfl⟩ := Prism.of_point y
  obtain ⟨P,z,x,e,hx,rfl⟩ := hy
  rw [ptMap_point] at e
  obtain ⟨T,φ,ψ,eq⟩ := Prism.common _ _ _ _ e
  rw [← Q.star_eq (primeMap ψ T.star), ← point_map,
    ← rainBasic_map P T φ x]
  apply flash _ t
  rw [Hom.naturality,hx, ← Hom.naturality,eq]
  rfl

include t in
lemma lit [ChartedAPI R.k] {L} (g : X.Tempered c h B)
    (test : X.PassesRaw c h B L)
    {y} (hy : Round Y (ptMap (nest c Y j).map y) B) :
    (nest c Y j).gd.LitOn ((nest c Y j).gd.hull {y})
      (EPicR.pull (nest c Y j).gdMap (EPicR.pull a.special.gdMap L)) y := by
  rw [← pull_lend c h]
  apply ((test _ _ (litKey h t hy)).lit g.fresh g.charted
    (Film.isOpen_home g.taut _).isLocallyClosed (Film.stable_home g.taut _)).pull
  intro z hz
  refine ⟨?_,mapsTo_hull (lendMap c h j a) (Set.mapsTo_singleton.mpr ?_) hz⟩
  · have et : t.color (ptMap (shell c Y j) z) = t.color (ptMap (shell c Y j) y) :=
      hull_min (Set.singleton_subset_iff.mpr (by exact rfl))
        (isClosed_eq (t.lc.continuous.comp (continuous_ptMap _)) continuous_const)
        (warm t _) hz
    obtain ⟨_,k⟩ := exists_round (ptMap (nest c Y j).map z)
    rw [← et]
    exact Film.key_subset (litKey h t k)
  · simp

end

variable [ChartedAPI R.k] [CourtyardAPI R.k] [PDAPI R.k]
  {X : Film D S} {M : EPicR X.Y.gd}

lemma test (v : X.screen.Valid) {B} (w : X.Burn M B) :
    ∃ I : {U : Screen D S // U.Valid},
      ∀ Y : Film D S, I.1 ≤ Y.screen → Charted Y.Y.space →
        ∀ (a : Walk X Y) p, Round Y p B →
          Y.Y.gd.PD (𝟙 _) p (EPicR.pull a.special.gdMap M) := by
  obtain ⟨_,_,g,h,b,k⟩ := w
  obtain ⟨I,hi,v,t⟩ := b.firm.captures X.screen v
  refine ⟨⟨I,v⟩,fun Y l cy a p r => ?_⟩
  obtain ⟨m⟩ := l
  obtain ⟨u⟩ := t Y.screen _ _ m.reads a.reads
  let N := nest g.brooch Y (hi.trans m.map.le)
  refine PDAPI.of_lit (F := N.gdMap) ?_ ?_ ?_ (range_nest b.firm r)
    (fun y e => lit h u b k (e ▸ r))
  · apply N.act.fresh.tileBase
    exact b.chart.pb cy (S.atlas_pqp _).charted _ _
  · exact N.equivariant.actor_cart
  · exact (b.firm.branch.pb_snd _).finiteMap.universallyClosed

public lemma glows [ScreenAPI R] (v : X.screen.Valid) (w : X.CanBurn M) : Glows X M := by
  let V := {U : Screen D S // U.Valid}
  have : Nonempty V := ⟨X.screen,v⟩
  have : IsDirectedOrder V := ⟨fun i j =>
    let ⟨k,h,t,e⟩ := ScreenAPI.join i.2 j.2
    ⟨⟨k,h⟩,t,e⟩⟩
  choose I h using fun B => test v (w B)
  obtain ⟨j,hj⟩ := (Set.finite_range I).bddAbove
  refine ⟨j.val,j.2,fun Y l cy a p => ?_⟩
  obtain ⟨B,r⟩ := exists_round p
  exact h B Y (le_trans (show (I B).val ≤ j.val from hj ⟨B,rfl⟩) l) cy a p r

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
