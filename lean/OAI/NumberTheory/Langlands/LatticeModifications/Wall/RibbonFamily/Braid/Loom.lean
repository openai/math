module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas
public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic
public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import OAI.NumberTheory.Langlands.AG.Limits
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid.Baste
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Layout
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-!
# Dynamic stability of an ordinary ideal

At finite raw level, a closed actor-stable set has an ideal stable even
for arbitrary inputs acting modulo the **ordinary** input ideal. Apply
`stable_cut` downstairs using that both raw ordinary atlas and castle
are principal opens in affine space.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} (S : Shape R) (l : ℕ)

private lemma table_haven : Haven (S.table l) :=
  (Haven.affineSpace _).principal (S.glyph l) (fun h => glyph_injective h)
    (fun x => ⟨_,fun g => by rw [glyph_range, ← map_glyphTint]⟩)

private lemma castle_haven : Haven (S.castle l) :=
  (Haven.affineSpace _).principal (S.paw l) (fun h => paw_injective h)
    (fun x => ⟨_,fun g => by rw [paw_range, ← map_pawTint]⟩)

private lemma core_law (X : Space R.k) :
    PerfectEquiv R.p (X.coreProj R.p) := by
  intro A _
  exact Function.bijective_iff_has_inverse.mpr ⟨X.map (inv (core.proj R.p A)),
    fun x => by erw [coreProj_app,← X.map_comp,IsIso.hom_inv_id,X.map_id],
    fun x => by rw [coreProj_app,← X.map_comp,IsIso.inv_hom_id,X.map_id]⟩

private abbrev Loom := S.atlas l ×ₛ S.atlas l
private abbrev Desk := S.table l ×ₛ S.table l

private def raster : Loom S l ⟶ Desk S l := prod.map (S.page l) (S.page l)

private def walk : S.castle l ×ₛ Desk S l ⟶ Desk S l where
  app u := (u.2.1, (S.dance l).act u.1 u.2.2)
  naturality _ _ := Prod.ext rfl ((S.dance l).natural ..).symm

private lemma raster_step {A : R.Alg} (x : Loom S l A) (q : S.inputs A)
    (a : S.Actor l A) (ha : a.Fits q) (h : ∀ i, core.proj R.p A (q i) = 0) :
    ∃ g : S.castle l A,
      (raster S l).app (x.1, ha.act x.2) = (walk S l).app (g, (raster S l).app x) :=
  ⟨_, Prod.ext rfl (S.castAct_natural l (q := q) (q' := 0) _ h ⟨a,ha⟩ x.2)⟩

@[expose] public def Tulip (Z : Set (S.atlas l ×ₛ S.atlas l).Pt) : Prop :=
  ∀ (x : (S.atlas l ×ₛ S.atlas l) (baseAlg R.k)) (a : S.Actor l (baseAlg R.k)) (ha : a.Fits 0),
    point x ⊥ ∈ Z → point (X := S.atlas l ×ₛ S.atlas l) (x.1, ha.act x.2) ⊥ ∈ Z

private lemma perfect_base : PerfectRing (baseAlg R.k) R.p :=
  inferInstanceAs (PerfectRing R.k R.p)

set_option backward.isDefEq.respectTransparency.types false in
private lemma desk_cut (Z : Set (Loom S l).Pt) (hc : IsClosed Z) (hs : Tulip S l Z) :
    ∃ I : QIdeal (Desk S l), I.FG ∧ ptMap (raster S l) ⁻¹' I.vanishing = Z ∧
      ∀ {A} (x : Desk S l A) (g : S.castle l A),
        I.val x = ⊥ → I.val ((walk S l).app (g,x)) = ⊥ := by
  have hr : PerfectEquiv R.p (raster S l) := core_law (Desk S l)
  have hg : PerfectEquiv R.p (S.stamp l) := core_law (S.castle l)
  let T := ptMap (raster S l) '' Z
  have ht : IsClosed T := hr.isHomeomorph.isClosedMap _ hc
  have he : ptMap (raster S l) ⁻¹' T = Z :=
    Set.preimage_image_eq _ hr.isHomeomorph.bijective.1
  have ok : ∀ x : Desk S l (baseAlg R.k), ∀ g,
      point x ⊥ ∈ T → point ((walk S l).app (g,x)) ⊥ ∈ T := by
    have := perfect_base (R := R)
    intro x g
    obtain ⟨y,rfl⟩ := (hr _).2 x
    obtain ⟨p,rfl⟩ := (hg _).2 g
    have e : (raster S l).app (y.1,(permit_fits p).act y.2) = _ :=
      show _ = (walk S l).app ((S.stamp l).app p,(raster S l).app y) from
      Prod.ext rfl (S.page_patrol l p y.2)
    rw [← e,← ptMap_point,← ptMap_point,← Set.mem_preimage,← Set.mem_preimage (s := T),he]
    exact hs y p.val (permit_fits p)
  obtain ⟨I,fg,r,st⟩ := stable_cut ((table_haven S l).prod (table_haven S l))
    (castle_haven S l) (walk S l) ht ok
  exact ⟨I, fg, by rw [r]; exact he, st⟩

set_option backward.isDefEq.respectTransparency.types false in
public lemma tulip_cut (Z : Set (S.atlas l ×ₛ S.atlas l).Pt) (hc : IsClosed Z) (hs : Tulip S l Z) :
    ∃ I : QIdeal (S.atlas l ×ₛ S.atlas l), I.FG ∧ I.vanishing = Z ∧
      ∀ {A} (x : (S.atlas l ×ₛ S.atlas l) A) (q : S.inputs A)
        (a : S.Actor l A) (ha : a.Fits q),
        (∀ i, core.proj R.p A (q i) = 0) →
        I.val x = ⊥ → I.val (x.1, ha.act x.2) = ⊥ := by
  obtain ⟨I,fg,e,h⟩ := desk_cut S l Z hc hs
  refine ⟨I.pull (raster S l),fg.pull _,by rw [I.vanishing_pull]; exact e,?_⟩
  intro A x q a ha hq
  obtain ⟨g,e⟩ := raster_step S l x q a ha hq
  rw [I.val_pull,I.val_pull,e]
  exact h _ g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid
