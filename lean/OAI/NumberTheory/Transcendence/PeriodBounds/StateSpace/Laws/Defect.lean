module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# StateSpace defects (*Arithmetic estimates* §E.6) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

open MeasureTheory
open scoped ENNReal

class DefectLaw : Prop where
  tendsto_D_restrict [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t ι) :
    Tendsto (fun B => ENNReal.ofReal (Arena.D (A.shift (x.restrict B) (-s)) (y.restrict B)))
      atTop (𝓝 (x.Ds s y))
  tendsto_D_rho [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t ι) :
    Tendsto (fun n => ENNReal.ofReal (Arena.D (A.shift (x.rho n) (-s)) (y.rho n)))
      atTop (𝓝 (x.Ds s y))
  D_restrict_le [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : ℝ) (x y : StateSpace A t ι) (B : DigitBand ι) :
    ENNReal.ofReal (Arena.D (A.shift (x.restrict B) (-s)) (y.restrict B)) ≤ x.Ds s y
  D_eq_length_low [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    (x.D y).toReal = x.length - (x.lowOut y).length
  D_eq_length_high [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    (x.D y).toReal = (x.highOut y).length - y.length
  Ds_lt_top [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s) {x y : StateSpace A t ι}
      (hx : x.Localized) (hy : y.Localized) :
    x.Ds s y < ⊤

  tendsto_real_D_rho [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s) {x y : StateSpace A t ι}
      (hx : x.Localized) (hy : y.Localized) :
    Tendsto (fun n => Arena.D (A.shift (x.rho n) (-s)) (y.rho n))
      atTop (𝓝 (x.Ds s y).toReal)
  Ds_zero [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : t.width ≤ s) (x y : StateSpace A t ι) :
    x.Ds s y = 0
  Ds_anti [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) (x y : StateSpace A t ι) :
    x.Ds s y ≤ x.Ds r y
  lowerSemicontinuous_Ds [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (s : ℝ) :
    LowerSemicontinuous (fun p : StateSpace A t ι × StateSpace A t ι => p.1.Ds s p.2)
  Ds_chord [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s)
      (x x' y y' : StateSpace A t ι) (z : I) :
    (chord x x' z).Ds s (chord y y' z) ≤
      ENNReal.ofReal (1-z) * x.Ds s y + ENNReal.ofReal z * x'.Ds s y'
  Ds_wCenter [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s)
      (x y : C(Circle,StateSpace A t ι)) :
    (wCenter x).Ds s (wCenter y) ≤ ∫⁻ z, (x z).Ds s (y z) ∂circleMeasure
  Ds_triangle [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
      (x y z : StateSpace A t ι) :
    x.Ds (r+s) z ≤ x.Ds r y + y.Ds s z

class DefectOpLaw : Prop where
  Ds_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t ι) (x' y' : StateSpace A t κ) :
    (x.tensor x').Ds s (y.tensor y') = x.Ds s y + x'.Ds s y'
  Ds_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t ι) (e : ι ≃ κ) :
    (x.reindex e).Ds s (y.reindex e) = x.Ds s y
  Ds_grade [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t (ι ⊕ κ)) :
    x.gradeQ.Ds s y.gradeQ + x.gradeK.Ds s y.gradeK ≤ x.Ds s y

class DefectCutLaw : Prop where
  Ds_out [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s) (x x' y y' : StateSpace A t ι) :
    (x.lowOut x').Ds s (y.lowOut y') + (x.highOut x').Ds s (y.highOut y') ≤
      x.Ds s y + x'.Ds s y'
  Ds_slice [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t ι) (r : t.Span) :
    (x.sliceLow r).Ds s (y.sliceLow r) + (x.sliceHigh r).Ds s (y.sliceHigh r) ≤ x.Ds s y
  Ds_rebase [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s) {t' : Therm} (h : t.width = t'.width)
      (x y : StateSpace A t ι) :
    (x.rebase t').Ds s (y.rebase t') = x.Ds s y

class DefectPileLaw : Prop where
  Ds_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {s : ℝ} (hs : 0 ≤ s) {κ : Type} [Fintype κ]
      (x y : κ → StateSpace A t ι) :
    (pile x).Ds s (pile y) = ∑ i, (x i).Ds s (y i)

class DefectActionLaw : Prop where
  Ds_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {s : ℝ} (hs : 0 ≤ s) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x y : StateSpace A t ι) :
    (x.act g).Ds s (y.act g) = x.Ds s y
  shear_dist_sq [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    dist ((x.tensor y).act (Matrix.fromBlocks 1 1 0 1)) (x.tensor y) ^ 2 ≤
      2 * t.width * (x.D y).toReal

export DefectLaw (tendsto_D_restrict tendsto_D_rho D_restrict_le D_eq_length_low
  D_eq_length_high Ds_lt_top tendsto_real_D_rho Ds_zero Ds_anti lowerSemicontinuous_Ds
  Ds_chord Ds_wCenter Ds_triangle)
export DefectOpLaw (Ds_tensor Ds_reindex Ds_grade)
export DefectCutLaw (Ds_out Ds_slice Ds_rebase)
export DefectPileLaw (Ds_pile)
export DefectActionLaw (Ds_act shear_dist_sq)

class DefectFacts : Prop where
  defectLaw : DefectLaw
  defectOpLaw : DefectOpLaw
  defectCutLaw : DefectCutLaw
  defectPileLaw : DefectPileLaw
  defectActionLaw : DefectActionLaw

attribute [instance] DefectFacts.defectLaw DefectFacts.defectOpLaw DefectFacts.defectCutLaw
  DefectFacts.defectPileLaw DefectFacts.defectActionLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
