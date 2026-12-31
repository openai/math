module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard

/-!
# Transport of exact marked loci under refinement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space GD Rain Ordnance

namespace Clasp

variable {R : Roster} {S : Shape R} {A : Ordnance S} (c : Clasp S)

open Shape

variable (Y : A.Rig) (j : (c.l : ℕ∞) ≤ Y.O.level)

abbrev nest :=
  c.stage.pull (Y.farm.special.equivariant_base.trans (S.equivariant_forget j))

def shell : (c.nest Y j).space ⟶ c.site Y.screen j :=
  pb.lift ((c.nest Y j).map ≫ Y.farm.special.map) _ (pb.condition ..).symm

variable {X Y : A.Rig}
  (h : (X.O.level : ℕ∞) ≤ c.l) (j : (c.l : ℕ∞) ≤ Y.O.level)
  (a : X.Arrow Y)

def lend : (c.nest Y j).space ⟶ (c.hearth X h).space :=
  pb.lift ((c.nest Y j).map ≫ a.special.map) (pb.fst ..) (by
    ext T y
    change X.O.spBase.app ((a.special.map ≫ X.farm.special.map).app y.1.2) =
      (S.forget h).app (c.f.app y.1.1)
    rw [a.special.over,y.2]
    exact (a.map.layer.base _).trans (S.forget_forget _ j h).symm)

lemma lend_equivariant :
    (c.nest Y j).act.Equivariant (c.hearth X h).act (c.lend h j a) where
  le := j
  inputs y := Y.farm.special.equivariant_base.inputs y.1.2
  action b y hb := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact (a.special.equivariant.action b y.1.2 hb).trans
      (X.farm.special.act.act_congr (Actor.lower_lower _ _ _).symm rfl)

def lendMap : (c.nest Y j).gd.Map (c.hearth X h).gd (c.lend h j a) :=
  (c.lend_equivariant h j a).map

lemma pull_lend (L : EPicR X.farm.special.gd) :
    EPicR.pull (c.lendMap h j a) (EPicR.pull (c.leaveMap X h) L) =
      EPicR.pull (c.nest Y j).gdMap (EPicR.pull a.transplant.map L) := by
  change EPicR.pull (c.lendMap h j a) (EPicR.pull (c.leaveMap X h) L) =
    EPicR.pull (c.nest Y j).equivariant.map (EPicR.pull a.special.equivariant.map L)
  rw [← EPicR.pull_comp, ← EPicR.pull_comp, lendMap, leaveMap,
    ← Reframe.Equivariant.gd_trans]
  erw [← Reframe.Equivariant.gd_trans]
  rfl

variable {c h j a} (t : c.Amber X.screen Y.screen j a.map.layer)

set_option backward.isDefEq.respectTransparency.types false in
lemma Amber.color_stable (δ) :
    (c.nest Y j).gd.Stable {y | t.color (ptMap (c.shell Y _) y) = δ} := by
  intro z
  obtain ⟨P,⟨y,b,hb⟩,rfl⟩ := Prism.of_point z
  simp only [Set.mem_ofPred,ptMap_point]
  have hb0 : b.Fits 0 := by
    change b.Fits ((S.zeroInput _).app (Y.farm.special.base.app y.1.2))
    rw [Y.farm.special.equivariant_base.inputs]
    exact hb
  apply (congrArg (· = δ) _).to_iff
  symm
  exact t.act _ _ b hb0 ⟨_,_,hb0.lower _⟩ rfl (Y.farm.special.equivariant.act b _ hb).symm rfl rfl _

variable (h)
lemma Amber.light (P : Prism R.k) (y : (c.nest Y j).space P.R)
    (x : S.atlas ⊤ P.R)
    (e : (S.forget le_top).app x = Y.farm.special.base.app y.1.2) :
    ptMap (c.lend h j a) (point y P.star) ∈
      c.key X h (rainBasic P x) (t.color (ptMap (c.shell Y _) (point y P.star))) := by
  let z := (c.wall X h).app ((c.lend h j a).app y)
  obtain ⟨Q,f,i,d,g,r,hue,u⟩ := t.hit P x ((c.shell Y j).app y) e
  rw [key, Set.mem_preimage, ptMap_point, ptMap_point, ptMap_point]
  refine ⟨Q,(c.markedSpace X.screen h).map f z,i,d,⟨?_,r,hue,?_⟩,?_,by rw [g,rainBasic_map]⟩
  · rw [g, Hom.naturality]
    change _ = c.f.app (c.Z.map f y.1.1)
    rw [Hom.naturality,← show _ = c.f.app y.1.1 from y.2.symm,← S.forget_forget x le_top j,e]
    rfl
  · rw [u]
    exact congrArg (X.O.sp.map f) (congrArg (fun k => k.app y.1.2) a.special.over.symm)
  · rw [point_map,P.star_eq (primeMap f Q.star)]

def BasicAt (Y : A.Rig) (p : Y.farm.special.space.Pt) (B : Set R.I) :=
  ∃ (P : Prism R.k) (y : Y.farm.special.space P.R) (x : S.atlas ⊤ P.R),
    point y P.star = p ∧ (S.forget le_top).app x = Y.farm.special.base.app y ∧ rainBasic P x = B

lemma exists_basic (p) : ∃ B, BasicAt Y p B := by
  obtain ⟨P,y,rfl⟩ := Prism.of_point p
  obtain ⟨x,e⟩ := S.climb le_top (Y.farm.special.base.app y)
  exact ⟨_,P,y,x,rfl,e,rfl⟩

variable {B : Set R.I}

lemma Firm.range_nest (f : c.Firm B) {p} (hp : BasicAt Y p B) :
    p ∈ Set.range (ptMap (c.nest Y j).map) := by
  obtain ⟨P,y,x,rfl,e,rfl⟩ := hp
  obtain ⟨Q,φ,z,hz⟩ := f.cover P x (le_refl _)
  refine ⟨point (X := (c.nest Y j).space) ⟨(z,Y.farm.special.space.map φ y),?_⟩ Q.star, ?_⟩
  · change c.f.app z = (S.forget j).app (Y.farm.special.base.app _)
    rw [← hz,Hom.naturality,← S.forget_forget x le_top j,e]
    simp only [Hom.naturality]
  · erw [ptMap_point]
    exact (point_map _ y _).trans (by rw [P.star_eq (primeMap φ Q.star)])

lemma Amber.key {y} (hy : BasicAt Y (ptMap (c.nest Y j).map y) B) :
    ptMap (c.lend h j a) y ∈ c.key X h B (t.color (ptMap (c.shell Y _) y)) := by
  obtain ⟨Q,y,rfl⟩ := Prism.of_point y
  obtain ⟨P,z,x,e,hx,rfl⟩ := hy
  rw [ptMap_point] at e
  obtain ⟨T,φ,ψ,eq⟩ := Prism.common _ _ _ _ e
  rw [← Q.star_eq (primeMap ψ T.star), ← point_map,
    ← rainBasic_map P T φ x]
  apply t.light
  rw [Hom.naturality,hx, ← Hom.naturality,eq]
  rfl

include t in
lemma Amber.lit {s L} (test : c.Fires X h s B L)
    {y} (hy : BasicAt Y (ptMap (c.nest Y j).map y) B)
    (in_s : ptMap a.transplant.sp (ptMap (c.nest Y j).map y) ∈ s) :
    (c.nest Y j).gd.LitOn ((c.nest Y j).gd.hull {y})
      (EPicR.pull (c.nest Y j).gdMap (EPicR.pull a.transplant.map L)) y := by
  rw [← c.pull_lend h]
  have e : c.lend h j a ≫ c.leave X h = (c.nest Y j).map ≫ a.transplant.sp := rfl
  rw [← ptMap_comp, ← e,ptMap_comp] at in_s
  apply (test _ _ (t.key h hy) in_s).pull
  intro z hz
  refine ⟨?_,mapsTo_hull (c.lendMap h j a) (Set.mapsTo_singleton.mpr ?_) hz⟩
  · have et : t.color (ptMap (c.shell Y j) z) = t.color (ptMap (c.shell Y j) y) :=
      hull_min (Set.singleton_subset_iff.mpr (by exact rfl))
        (isClosed_eq (t.lc.continuous.comp (continuous_ptMap _)) continuous_const)
        (t.color_stable _) hz
    obtain ⟨_,k⟩ := exists_basic (ptMap (c.nest Y j).map z)
    rw [← et]
    exact key_subset (t.key h k)
  · simp

end Clasp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
