module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.BasicU
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModelGeom

/-!
Diagrams of universal trays for the period comparison.

* A: arithmetic tray
* AW: variant with unramified base
* R: generic fibre
* S: generic fibre for the SNC pair
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep

lemma ValBase.arrow_chart {J : Type*} [Category* J] {G H : J ⥤ PairScheme}
    {A B : Type} [CommRing A] [CommRing B]
    {u : ValBase G A} {v : ValBase H B} {η : H ⟶ G} {φ : A →+* B}
    (h : u.pull η = v.pre φ) :
    u.chart.post ((valPL .small).preMap η) = v.chart.pre (Prelog.unitsMap φ).bundle := by
  rw [← ValBase.pull_chart, h, ValBase.pre_chart]

namespace Period

open Arith.Local

variable (p : ℕ) [Fact p.Prime]

abbrev A := (baseZ p).chart.UB
abbrev AW := (baseW p).chart.UB
abbrev R := (baseK p).chart.UB
abbrev S := (snChart p).UB

abbrev toW (L : ℕ∞) : (A p L).Hom (AW p L) :=
  (baseZ p).chart.UBmap (baseW p).chart le_rfl (algebraMap _ _) (.id _) (by
    rw [← ValBase.pre_chart, baseW_pre_Z]
    rfl)

abbrev fromW (L : ℕ∞) : TrayCoeffs.Map (valSites.preMap (specialize p)) (AW p L) (R p L) :=
  (baseW p).chart.UBmap (baseK p).chart le_rfl (algebraMap _ _) _
    (ValBase.arrow_chart (baseW_specialize p))

abbrev loc (L : ℕ∞) : TrayCoeffs.Map (valSites.preMap (specialize p)) (A p L) (R p L) :=
  (baseZ p).chart.UBmap (baseK p).chart le_rfl (algebraMap _ _) _
    (ValBase.arrow_chart (baseZ_specialize p))

lemma loc_triangle (L : ℕ∞) :
    (fromW p L).arrow.comp (toW p L).arrow = (loc p L).arrow := by
  rw [← TrayCoeffs.Map.comp_arrow, fromW, toW, PLRingCoeffs.Chart.comp_UBmap]
  exact PLRingCoeffs.Chart.UBmap_arrow_congr
    (IsScalarTower.algebraMap_eq _ (W p) _).symm (PLRingCoeffs.Arrow.comp_id _)

abbrev sn (L : ℕ∞) : TrayCoeffs.Map (snCenters p).sitesMap (S p L)
    ((R p L).reindex (openF p)) :=
  (snChart p).UBmap ((baseK p).chart.reindex (openF p)) le_rfl (.id _) (snCenters p).pl
    (sn_chart p)

variable {p} {L K : ℕ∞}

abbrev moveA (h : K ≤ L) (g : GQp p) :
    TrayCoeffs.Map (valSites.preMap (twist g)) (A p L) ((A p K).reindex (bc g)) :=
  (baseZ p).chart.UBmap ((baseZ p).chart.reindex (bc g)) h (.id _)
    ((valPL .small).preMap (twist g)) (by
      exact ValBase.arrow_chart (v := (baseZ p).reindex (bc g)) (φ := .id _)
        ((baseZ_twist g).trans (ValBase.pre_id _).symm))

abbrev moveR (h : K ≤ L) (g : GQp p) :
    TrayCoeffs.Map (valSites.preMap (twistK g)) (R p L) ((R p K).reindex (bc g)) :=
  (baseK p).chart.UBmap ((baseK p).chart.reindex (bc g)) h g.toRingHom
    ((valPL .small).preMap (twistK g)) (by
      exact ValBase.arrow_chart (v := (baseK p).reindex (bc g)) (φ := g.toRingHom)
        (baseK_twist g))

abbrev moveS (h : K ≤ L) (g : GQp p) :
    TrayCoeffs.Map (snTwist g).sitesMap (S p L) ((S p K).reindex (snBC g)) :=
  (snChart p).UBmap ((snChart p).reindex (snBC g)) h g.toRingHom (snTwist g).plsMap
    (sn_twist_chart g)

lemma loc_move (h : K ≤ L) (g : GQp p) :
    ((loc p K).reindex (bc g)).arrow.comp (moveA h g).arrow =
      (moveR h g).arrow.comp (loc p L).arrow := by
  rw [loc, loc, PLRingCoeffs.Chart.reindex_UBmap]
  apply PLRingCoeffs.Chart.UBmap_arrow_square
  · apply RingHom.ext; intro x; symm
    change g (algebraMap ℤ_[p] _ x) = algebraMap ℤ_[p] _ x
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (Qpbar p)]
    exact g.commutes _
  · have := congrArg (fun t => ((valPL .small).preMap t).arrow) (specialize_twist g)
    rw [PLRingCoeffs.preMap_comp, PLRingCoeffs.preMap_comp] at this
    exact this

lemma sn_move (h : K ≤ L) (g : GQp p) :
    ((sn p K).reindex (snBC g)).arrow.comp (moveS h g).arrow =
      ((moveR h g).reindex (openF p)).arrow.comp (sn p L).arrow := by
  unfold sn moveR
  erw [PLRingCoeffs.Chart.reindex_UBmap, PLRingCoeffs.Chart.reindex_UBmap]
  exact PLRingCoeffs.Chart.UBmap_arrow_square rfl (sn_twist_sq g)


section Model

open LogSch

variable {J : Type*} [Category* J] {B : Type} [CommRing B]
  {M : J ⥤ LogSch} {c : DChart (Prelog.units B).bundle M} {α : B →+* W p}

/-- Restrict U from the model to the generic fibre. -/
abbrev OverModel.gen
    {F : J ⥤ LogFam (units (Sp (Qpbar p)))} {m : total F ⟶ M}
    (h : OverModel c α m) (L : ℕ∞) :
    TrayCoeffs.Map (sitesMap m) (c.UB L) ((chart F).UB L) :=
  c.UBmap (chart F) le_rfl (generify α) (plsMap m) h.pl

/-- Restrict U from the model to arithmetic valuation rings. -/
abbrev OverCenter.aw {X : J ⥤ SchFT (Qpbar p)}
    {l : LogCenters (X ⋙ arith p) .small M}
    (h : OverCenter c α l) (L : ℕ∞) :
    TrayCoeffs.Map l.sitesMap (c.UB L) ((AW p L).reindex X) :=
  c.UBmap ((baseW p).chart.reindex X) le_rfl α l.pl h.pl

lemma Square.u {X : J ⥤ SNC (Qpbar p)}
    {m : total (X ⋙ SnPair.log _) ⟶ M} {l : LogCenters (X ⋙ openF p ⋙ arith p) .small M}
    (h : Square m l) (hm : OverModel c α m) (hl : OverCenter (X := X ⋙ openF p) c α l)
    (L : ℕ∞) :
    ((sn p L).reindex X).arrow.comp (hm.gen L).arrow =
      ((fromW p L).reindex (X ⋙ openF p)).arrow.comp (hl.aw L).arrow := by
  unfold sn fromW
  erw [PLRingCoeffs.Chart.reindex_UBmap, PLRingCoeffs.Chart.reindex_UBmap]
  exact PLRingCoeffs.Chart.UBmap_arrow_square rfl h.pl

end Model
end Period
end OAI.NumberTheory.Transcendence.Deep
