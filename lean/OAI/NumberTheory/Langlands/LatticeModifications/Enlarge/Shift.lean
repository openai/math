module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline

/-!
# Changing realization in a studio
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory DG

-- Reduce defeq costs for diagram isos
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {U : Studio ι} {L : Lab ι} {m : Seal.Mode} {Y Z : Mint U.heart}

/-- Comparison of two evaluations in different realizations,
simultaneous on the whole packet diagram, respecting
positive identifications (across the given change of realization). -/
structure Sightshift (x : U.Sightline L m Y) (z : U.Sightline L m Z)
    (f : Y.metal.C ⟶ Z.metal.C) (a : Y.up ⋙ f.h ≅ Z.up) where
  iso : U.sight L m Y ⋙ (Functor.whiskeringRight ..).obj f.h ≅ U.sight L m Z
  frame (i t) (l : U.roll.live i t) :
    (iso.hom.app (((U.stage L).gen m).obj i)).app t ≫ (z.iso i t l).hom =
      f.h.map (x.iso i t l).hom ≫ a.hom.app (U.roll.obj i t)

namespace Sightshift

variable {x : U.Sightline L m Y} {z : U.Sightline L m Z}
  {f : Y.metal.C ⟶ Z.metal.C} {a : Y.up ⋙ f.h ≅ Z.up} (s : Sightshift x z f a)

abbrev seen (t : U.test.Packet) : U.seen L m Y t ⋙ f.h ≅ U.seen L m Z t :=
  Functor.isoWhiskerRight s.iso ((evaluation ..).obj t)

theorem natural (X) {t t'} (k : t ⟶ t') :
    f.h.map (((U.sight L m Y).obj X).map k) ≫ (s.seen t').hom.app X =
      (s.seen t).hom.app X ≫ ((U.sight L m Z).obj X).map k :=
  (s.iso.hom.app X).naturality k

theorem seen_frame (i t) (l : U.roll.live i t) :
    (s.seen t).hom.app (((U.stage L).gen m).obj i) ≫ (z.iso i t l).hom =
      f.h.map (x.iso i t l).hom ≫ a.hom.app (U.roll.obj i t) :=
  s.frame i t l

end Sightshift

/-! ### The comparison at packet level for the composite -/

open CategoryTheory.Functor

private def onEnh {D E : DGCat.{0}} (C : DGCat.{0}) (F : Enh D E) :
    (F.post C.bar).h ⋙ underlying C E ≅
      underlying C D ⋙ (whiskeringRight ..).obj F.h := by
  refine NatIso.ofComponents (fun G => NatIso.ofComponents (fun _ => Iso.refl _) ?_) ?_
  · intro X Y u
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact F.comp_h_map G u
  · intro G G' v
    ext X
    change atV _ _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    exact atV_post_enh F v X

private def onTest {D E : DGCat.{0}} (S : Test ι) (f : D ⟶ E) :
    (f.diag S.T.bar).h ⋙ S.observe E ≅
      S.observe D ⋙ (whiskeringRight ..).obj f.h :=
  isoWhiskerRight (DMap.hMk (f.rep.post S.T.bar)) (S.observe E) ≪≫
    isoWhiskerRight (onEnh S.T f.rep) ((whiskeringLeft ..).obj S.gen)

private def route (Y : Mint U.heart) (L : Lab ι) (m : Seal.Mode)
    {E : DGCat.{0}} (f : Y.metal.C ⟶ E) : ((U.stage L).sec m).C ⟶ U.test.Rep E :=
  U.look Y L m ≫ f.diag U.test.T.bar

private def routeIso (Y : Mint U.heart) (L : Lab ι) (m : Seal.Mode)
    {E : DGCat.{0}} (f : Y.metal.C ⟶ E) :
    (route Y L m f).h ⋙ U.test.observe E ≅
      U.sight L m Y ⋙ (whiskeringRight ..).obj f.h :=
  isoWhiskerRight ((U.look Y L m).hComp (f.diag _)) (U.test.observe E) ≪≫
    isoWhiskerLeft (U.look Y L m).h (onTest U.test f)

variable [CanvasLaw] {b : ℕ}

/-! ### Prices for the composite -/

private theorem route_runs {r s t : ℝ} (v : U.Valid L b) (m : Seal.Mode)
    (y : Y.Good r) (z : Z.Good s) {f : Y.metal.C ⟶ Z.metal.C}
    (hf : f.Shows Y.metal.price Z.metal.price t) :
    (U.stage L).Runs m (U.test.venue Z.metal.price (v.priced z).feasible).P.price
      (r * t) (route Y L m f) := by
  intro w hw
  obtain ⟨σ, _, _, _, P, c, _⟩ := v.plank
  obtain ⟨u, hu, rfl⟩ := c hw
  refine DMap.shows_of_trans
    ((P.shines Z.metal v.rich (h := (v.priced z).feasible) v.inside hu hw).shows z.metal) ?_
  have e : f.diag U.test.T.bar ≫ P.light Z.metal = P.light Y.metal ≫ f.diag _ :=
    f.diag_pull P.arm.barMap
  rw [mul_one, route, Category.assoc, e, ← Category.assoc]
  exact (((v.shines m y P).post (N := Z.metal) y.metal hf) hu hw).shows z.metal

/-- The relative form of evaluation uniqueness. -/
private theorem align {r s : ℝ} (v : U.Valid L b) (hz : Z.Good s) (z : U.Sightline L m Z)
    {F : ((U.stage L).sec m).C ⟶ U.test.Rep Z.metal.C}
    (h : (U.stage L).Runs m (U.test.venue Z.metal.price (v.priced hz).feasible).P.price r F)
    (w : (U.roll.post Z.up).Frame ((((U.stage L).gen m).post F.h).post (U.test.observe _))) :
    F = U.look Z L m ∧
    ∃ i : F.h ⋙ U.test.observe _ ≅ U.sight L m Z, ∀ j t (l : U.roll.live j t),
      (i.hom.app (((U.stage L).gen m).obj j)).app t ≫ (z.iso j t l).hom =
        ((w.vertex j).iso t l).hom := by
  have clean := Test.clean (M := Z.metal) v.rich.resolves
  obtain ⟨e, he⟩ := clean.agree v.toCorrect.positive w
    (y := ((U.stage L).gen m).post (U.look Z L m).h) z
  obtain ⟨i, hi⟩ := v.ready.iso
    (fun _ l => m.complete ((v.priced hz).complete (v.inside l))) h (v.look m hz).runs e
  refine ⟨?_, isoWhiskerRight (isoH i) (U.test.observe _), fun j t l => ?_⟩
  · exact (DMap.mk_rep _).symm.trans ((DMap.mk_eq.mpr ⟨i⟩).trans (DMap.mk_rep _))
  · change ((U.test.observe Z.metal.C).map (atV i.hom _)).app t ≫ _ = _
    rw [hi j]
    exact he j t l

/-- Compare through the given price-compatible realization change, aligning any pair of frames. -/
theorem sightshift {r s t : ℝ} (v : U.Valid L b) (y : Y.Good r) (hz : Z.Good s)
    (x : U.Sightline L m Y) (z : U.Sightline L m Z) {f : Y.metal.C ⟶ Z.metal.C}
    (hf : f.Shows Y.metal.price Z.metal.price t) (a : Y.up ⋙ f.h ≅ Z.up) :
    U.look Y L m ≫ f.diag U.test.T.bar = U.look Z L m ∧
    Nonempty (Sightshift x z f a) := by
  let i := routeIso Y L m f
  let g := (U.stage L).gen m
  let w : (U.roll.post Z.up).Frame (g.post (U.sight L m Y ⋙ (whiskeringRight ..).obj f.h)) :=
    (x.post f.h).restrict (U.roll.matchPost a)
  let u := w.ofIso (g.postIso i)
  obtain ⟨eq, j, hj⟩ := align v hz z (route_runs v m y hz hf) u
  refine ⟨eq, ⟨i.symm ≪≫ j, fun k t l => ?_⟩⟩
  change ((i.inv.app (g.obj k)).app t ≫ (j.hom.app (g.obj k)).app t) ≫ _ =
    ((w.vertex k).iso t l).hom
  erw [Category.assoc, hj k t l]
  change (((i.app (g.obj k)).app t).inv ≫ ((i.app (g.obj k)).app t).hom ≫ _) = _
  rw [Iso.inv_hom_id_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
