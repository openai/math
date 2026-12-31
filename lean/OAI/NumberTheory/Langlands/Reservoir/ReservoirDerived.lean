module
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirBase
public import OAI.NumberTheory.Langlands.DG.Db.IntegerRelay

/-! Effective fixed-width coefficients and their comparison to the enlarged ones. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open Depths DG _root_.CategoryTheory Functor

variable {I : Type} (U : UFrame I) (P : I → Cloud) (w : Width)
  [∀ i, QLinear (P i).C] [Db.Law]

/-- Enlarged dg category. -/
abbrev D := (Db.step U (ap P w)).cat

abbrev dPrice := Db.stepPrice U (ap P w)

section dWide
variable {w} {v u : Width} (h : w ≤ v)

abbrev dWide : D U P w ⟶ D U P v :=
  Db.stepRelay U _ (fun i ↦ Aperture.widen_scales (P i).C h)

variable [U.CI] [BUP.Law]

theorem dWide_shows :
    (dWide U P h).Shows (dPrice U P w) (dPrice U P v) ((w : ℝ) / v) :=
  Db.step_shows _ _ _ (div_pos w.2 v.2)

theorem dWide_refl : dWide U P (le_refl w) = 𝟙 _ :=
  Db.step_id U (fun i ↦ Aperture.widen_scales (P i).C (le_refl w))

theorem dWide_seq (k : v ≤ u) : dWide U P (h.trans k) = dWide U P h ≫ dWide U P k :=
  Db.step_seq U _ (fun i ↦ Aperture.widen_scales (P i).C h)
    _ (fun i ↦ Aperture.widen_scales (P i).C k)
    (fun i ↦ Aperture.widen_scales (P i).C (h.trans k)) (div_pos w.2 v.2) (div_pos v.2 u.2)

end dWide


variable [Serre.Available.{0}] [Brew]

omit [Db.Law] in
instance qLinearBrew : QLinear (U.brew P).C :=
  inferInstanceAs (QLinear (U.jar P).cat)

/-- Effective dg category. -/
abbrev Eff := Db (basin U P w)

abbrev effPrice := Db.price (basin U P w)

section effWide
variable {w} {v u : Width} (h : w ≤ v)

abbrev effWide : Eff U P w ⟶ Eff U P v :=
  Db.drive (basinWide U P h) (Aperture.widen_exact _ h)

theorem effWide_shows :
    (effWide U P h).Shows (effPrice U P w) (effPrice U P v) ((w : ℝ) / v) :=
  Db.drive_shows _ (Aperture.widen_scales _ h) (div_pos w.2 v.2)

theorem effWide_refl : effWide U P (le_refl w) = 𝟙 _ :=
  Db.drive_id (AF.Exact.id _)

theorem effWide_seq (k : v ≤ u) :
    effWide U P (h.trans k) = effWide U P h ≫ effWide U P k :=
  Db.drive_seq _ (Aperture.widen_exact (U.brew P).C h) _ (Aperture.widen_exact _ k)

end effWide


variable [U.CI] [BUP.Law]

/-- Heart-level map from the unscaled tank. -/
abbrev intake := (fill U P w).seq (Db.stepUnit U (ap P w))

omit [Brew] in
theorem intake_scales :
    letI := (Db.step_integral U (ap P w)).iMeasured
    (intake U P w).Scales (w : ℝ)⁻¹ := by
  let := (Db.step_integral U (ap P w)).iMeasured
  simpa only [mul_one] using (fill_scales ..).seq (Db.step_scales U (ap P w))

omit [Brew] in
theorem intake_equiv : (intake U P w).IsEquiv :=
  (fill_equiv ..).seq (Db.step_equiv ..)

/-- Heart-level map from the brew. -/
abbrev canal := (stream U P w).seq (Db.stepUnit U (ap P w))

theorem canal_scales :
    letI := (Db.step_integral U (ap P w)).iMeasured
    (canal U P w).Scales 1 := by
  let := (Db.step_integral U (ap P w)).iMeasured
  simpa only [mul_one] using (stream_scales ..).seq (Db.step_scales U (ap P w))

theorem canal_exact : (canal U P w).Exact :=
  letI := (Db.step_integral U (ap P w)).iMeasured
  (canal_scales U P w).exact

theorem canal_full : (canal U P w).Full :=
  (stream_full ..).seq (Db.step_equiv ..).full

theorem canal_faithful : (canal U P w).Faithful :=
  (stream_faithful ..).seq (Db.step_equiv ..).faithful


/-- Comparison. -/
abbrev cmp : Eff U P w ⟶ D U P w := Db.vehicle _ (canal_exact U P w)

def cmpUp : Db.up (basin U P w) ⋙ (cmp U P w).h ≅
    (stream U P w).cat ⋙ Db.stepUp U (ap P w) :=
  Db.vehicleUp _ (canal_exact U P w)

theorem cmp_shows : (cmp U P w).Shows (effPrice U P w) (dPrice U P w) 1 :=
  Db.shows_realize _ (canal_scales U P w) zero_lt_one (Db.vehicleEnh_up ..)

theorem cmp_wide {w v} (h : w ≤ v) :
    cmp U P w ≫ dWide U P h = effWide U P h ≫ cmp U P v := by
  refine Eq.trans ?_ (Db.drive_vehicle _ (Aperture.widen_exact _ h) _ (canal_exact U P v)).symm
  obtain ⟨d⟩ := Db.step_up U _ (fun i ↦ Aperture.widen_scales (P i).C h) (div_pos w.2 v.2)
  obtain ⟨e⟩ := stream_wide U P h
  refine Db.hom_ext_into _ ?_ (Db.vehicleUp ..)
  exact isoWhiskerLeft _ (DMap.hComp ..) ≪≫ (associator ..).symm ≪≫
    isoWhiskerRight (cmpUp ..) _ ≪≫ associator .. ≪≫
    isoWhiskerLeft _ d ≪≫ (associator ..).symm ≪≫ isoWhiskerRight e.cat _

end OAI.NumberTheory.Langlands.Reservoir
