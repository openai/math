module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.Model
public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArLog
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull

/-!
# Arithmetic stalk criterion

For a map C → D of coefficients on arithmetic pairs,
from model sites to valuation sites by way of the center map,
a criterion that the resulting cohomology map is a quasi-isomorphism on
h stalks. Also the log colimit result to feed into this criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open CategoryTheory AlgebraicGeometry

variable {B k : Type} [CommRing B] [Field k] {ι : B →+* k} {w : ArPt k}

namespace ArPt.Space

abbrev log (v : w.Space ι) : PLRing := (Prelog.invUnits v.pair.incl).bundle

end ArPt.Space

namespace ArPair.Model

abbrev yPL (ι : B →+* k) := LogSch.pls (models ι)
abbrev vPL (ι : B →+* k) := (valPL .small).reindex (left ι ⋙ arSpace ι)

section

variable (v : w.Space ι)

abbrev logStalk (a : Model ι w) := ((yPL ι).obj a.obj).stalk (a.center v)

lemma v_log (a : Model ι w) : ((vPL ι).obj a.obj).stalk (a.point v) = v.log := rfl

variable {a b c : Model ι w}

abbrev logIncl (a : Model ι w) : (a.logStalk v).Hom v.log :=
  ((logCenters ι).pl.app a.obj).stalk (a.point v)

abbrev logStep ⦃a b : Model ι w⦄ (h : a ≤ b) : (a.logStalk v).Hom (b.logStalk v) :=
  ((yPL ι).move (map h)).stalk' _ _ (map_y_center v h)

lemma logStep_refl (a : Model ι w) : logStep v (le_refl a) = .id _ := by
  refine PLRingSh.Map.congr_stalk' (v := .id _) ?_ _ _ _ rfl
  rw [map_refl, PLRingCoeffs.move_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma logStep_trans (h : a ≤ b) (e : b ≤ c) :
    logStep v (h.trans e) = (logStep v e).comp (logStep v h) := by
  rw [logStep, logStep, logStep, ← PLRingSh.Map.comp_stalk']
  refine PLRingSh.Map.congr_stalk' ?_ ..
  rw [map_trans h e, PLRingCoeffs.move_comp]
  rfl

private lemma v_move_stalk_aux {X Y : PairScheme} (f : X ⟶ Y)
    (p : ValPair) (x : p.arrow ⟶ X) (y : p.arrow ⟶ Y) (h : x ≫ f = y) :
    ((valPL .small).move f).stalk' ⟨p, x⟩ ⟨p, y⟩ (congrArg (OverPoint.mk _) h) =
      .id (Prelog.invUnits p.incl).bundle := by
  subst y
  rfl

lemma v_move_stalk (h : a ≤ b) :
    ((vPL ι).move (map h)).stalk' _ _ (map_point v h) = .id v.log :=
  v_move_stalk_aux _ v.pair _ _ (eq_of_heq (OverPoint.mk.inj (map_point v h)).2)

lemma logStep_comm (h : a ≤ b) :
    (b.logIncl v).comp (logStep v h) = a.logIncl v := by
  calc
    _ = (((logCenters ι).pl.app b.obj).comp ((yPL ι).move (map h))).stalk'
        _ _ (map_y_center v h) :=
      (PLRingSh.Map.comp_stalk' _ _ _ _ _ rfl (map_y_center v h)).symm
    _ = (((vPL ι).move (map h)).stalk' _ _ (map_point v h)).comp (a.logIncl v) := by
      refine Eq.trans ?_ (PLRingSh.Map.comp_stalk' _ ((logCenters ι).pl.app a.obj)
        _ _ _ (map_point v h) rfl)
      exact PLRingSh.Map.congr_stalk' ((logCenters ι).pl.naturality (map h)).symm ..
    _ = _ := by rw [v_move_stalk]; rfl

end

/-- Over all models the divisorial log stalks at the center have
colimit the valuation log ring. -/
class LogColimit : Prop where
  ring {B k : Type} [CommRing B] [Field k] {ι : B →+* k} {w : ArPt k}
      (v : w.Space ι) :
    IsDirectLimit (fun _ _ h => (logStep v h).ring) (fun a => (a.logIncl v).ring)
  monoid {B k : Type} [CommRing B] [Field k] {ι : B →+* k} {w : ArPt k}
      (v : w.Space ι) :
    IsDirectLimit (fun _ _ h => (logStep v h).map) (fun a => (a.logIncl v).map)

/-! ## Criterion at the level of complexes -/

section

variable (C : Coeffs (ySites ι)) (D : Coeffs (vSites ι)) (v : w.Space ι)

abbrev yStalk (a : Model ι w) := (C.obj a.obj).stalk (a.center v)
abbrev vStalk (a : Model ι w) := (D.obj a.obj).stalk (a.point v)

abbrev yStep ⦃a b : Model ι w⦄ (h : a ≤ b) :
    a.yStalk C v ⟶ₖ b.yStalk C v :=
  (C.map (map h)).appAt (map_y_center v h)

abbrev vStep ⦃a b : Model ι w⦄ (h : a ≤ b) :
    a.vStalk D v ⟶ₖ b.vStalk D v :=
  (D.map (map h)).appAt (map_point v h)

variable {a b c : Model ι w}

lemma yStep_refl (a : Model ι w) : yStep C v (le_refl a) = .id _ :=
  CxSh.Arrow.congr_appAt (f' := .id _) (h' := rfl) (by rw [map_refl, Coeffs.map_id])

set_option backward.isDefEq.respectTransparency false in
lemma yStep_trans (h : a ≤ b) (e : b ≤ c) :
    yStep C v (h.trans e) = (yStep C v e).comp (yStep C v h) := by
  unfold yStep
  rw [← CxSh.Arrow.appAt_comp]
  exact CxSh.Arrow.congr_appAt (by rw [map_trans h e, Coeffs.map_comp])

lemma vStep_refl (a : Model ι w) : vStep D v (le_refl a) = .id _ :=
  CxSh.Arrow.congr_appAt (f' := .id _) (h' := rfl) (by rw [map_refl, Coeffs.map_id])

lemma vStep_trans (h : a ≤ b) (e : b ≤ c) :
    vStep D v (h.trans e) = (vStep D v e).comp (vStep D v h) := by
  unfold vStep
  rw [← CxSh.Arrow.appAt_comp]
  exact CxSh.Arrow.congr_appAt (by rw [map_trans h e, Coeffs.map_comp])

end

universe x y z

section

variable {C : Coeffs (ySites ι)} {D : Coeffs (vSites ι)}
variable (u : C.Arrow D) (hu : u.base = (centers ι).zar) (v : w.Space ι)

include hu in
lemma point_base (a : Model ι w) :
    (u.app a.obj).base (a.point v) = a.center v := by
  rw [← Coeffs.Arrow.base_app, hu]
  rfl

abbrev stalkArrow (a : Model ι w) : a.yStalk C v ⟶ₖ a.vStalk D v :=
  (u.app a.obj).appAt (point_base u hu v a)

set_option backward.isDefEq.respectTransparency false in
lemma stalkArrow_step {a b : Model ι w} (h : a ≤ b) :
    (stalkArrow u hu v b).comp (yStep C v h) =
      (vStep D v h).comp (stalkArrow u hu v a) := by
  unfold stalkArrow yStep vStep
  rw [← CxSh.Arrow.appAt_comp, ← CxSh.Arrow.appAt_comp]
  exact CxSh.Arrow.congr_appAt (u.naturality (map h)).symm

/-- Comparison to a fixed complex computes colimit. -/
def Compares : Prop :=
  ∃ (G : Cx.{z}) (t : ∀ a, a.vStalk D v ⟶ₖ G),
    (∀ a, (t a).Qiso) ∧
    (∀ {a b} (h : a ≤ b), (t b).comp (vStep D v h) = t a) ∧
    Cx.IsHColim (yStep C v) (fun a => (t a).comp (stalkArrow u hu v a))

end

/-- Cohomological comparison criterion. Universes:
stalks of C, stalks of D, comparison stalk complex. -/
class Criterion : Prop where
  locQiso {B k : Type} [CommRing B] [Field k] {ι : B →+* k}
    {C : Coeffs.{_, x} (ySites ι)} {D : Coeffs.{_, y} (vSites ι)}
    (u : C.Arrow D) (hu : u.base = (centers ι).zar)
    (n : ℤ) (bdC : ∀ P, (C.obj P).IsGE n) (bdD : ∀ P, (D.obj P).IsGE n)
    (pull : ∀ {P Q} (f : P ⟶ Q), (D.map f).IsPull)
    (stalk : ∀ (w : ArPt k) (v : w.Space ι), Compares.{z} u hu v) :
    LocQiso u.rg

end ArPair.Model
end OAI.NumberTheory.Transcendence.Deep
