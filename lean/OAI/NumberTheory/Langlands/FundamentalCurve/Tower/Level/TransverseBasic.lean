module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Transverse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Decomposing torsion degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


section

variable [HaveCompact] [B.Valid] [TotalKit B.R]

theorem transverse_eq (X : L.H.C) :
    L.transverse X = L.H.deg X - ∑' v, L.compactLength v X := by
  unfold transverse
  erw [dite_eq_left L.isBoundedSize_sub_compactLength.toIsTorsionSize]
  rfl

theorem isBoundedSize_transverse : IsBoundedSize L.transverse :=
  (funext (L.transverse_eq)).symm ▸ L.isBoundedSize_sub_compactLength

theorem transverse_eq_deg_iff (X : L.H.C) [IsTorsion X] :
    L.transverse X = L.H.deg X ↔ ∀ v, L.compactLength v X = 0 := by
  rw [L.transverse_eq, sub_eq_self]
  have hn i := (L.isBoundedSize_compactLength i).nonneg X
  constructor
  · exact fun h i => le_antisymm
      (((L.summable_compactLength X).le_tsum i (fun j _ => hn j)).trans_eq h) (hn i)
  · intro h; simp [h]

/-- Agreement via ambient isomorphism, also along level change. -/
theorem transverse_realize {L' : T.Level} {X : L.H.C} [IsTorsion X]
    {Y : L'.H.C} (e : IsoA ((L.horiz false).realize.c X) ((L'.horiz false).realize.c Y)) :
    L.transverse X = L'.transverse Y := by
  rw [transverse_eq, transverse_eq, ← (L.horiz false).realize.deg_eq,
    ← (L'.horiz false).realize.deg_eq]
  have : IsTorsion ((L.horiz false).realize.c X) :=
    ⟨((L.horiz false).realize.g.map_isZero (IsTorsion.zero (X := X))).of_iso
      ((L.horiz false).realize.fiber.app X)⟩
  exact (isBoundedSize_residual (HaveCompact.coprime B)).iso e

end


section

variable [L.CompactLaws] [SlopeKit B.R]

theorem CompactPt.loss_eq_zero_iff {L : T.Level} [L.CompactLaws] (x : L.CompactPt) (X) :
    x.loss X = 0 ↔ x.point X = 0 := by
  rw [← x.slope_zero, CompactPt.slope, CompactPt.loss, ← Place.Eval.done_iff,
    Place.Eval.Done, x.eval.trace_of_nonpos _ le_rfl, ENNReal.ofReal_zero, nonpos_iff_eq_zero]

end

section

variable [HaveCompact] [B.Valid] [T.Valid] [TotalOnKit B.R]

open _root_.MeasureTheory

theorem compactLength_support (v) (X) [IsTorsion X] :
    L.compactLength v X = 0 ↔ ∀ x : L.CompactPt, x.label = v → x.loss X = 0 := by
  rw [le_antisymm_iff.trans (and_iff_left ((L.isBoundedSize_compactLength v).nonneg X)),
    ← ENNReal.ofReal_eq_zero, ← L.lintegral_loss]
  have h := CompactPt.lowerSemicontinuous_loss X
  rw [lintegral_eq_zero_iff h.measurable]
  constructor
  · intro h0 x hx
    have hx' : x ∈ (L.compactLaw v).support := by rwa [L.support_compactLaw]
    refine nonpos_iff_eq_zero.mp (Measure.support_subset_of_isClosed (h.isClosed_preimage 0) ?_ hx')
    filter_upwards [h0] with y hy using hy.le
  · intro h0
    filter_upwards [L.ae_compactLaw v] with x hx using h0 x hx

variable [SlopeKit B.R]

theorem compactLength_eq_zero_iff (v) (X) [IsTorsion X] :
    L.compactLength v X = 0 ↔ ∀ x : L.CompactPt, x.label = v → x.point X = 0 := by
  simp_rw [compactLength_support, CompactPt.loss_eq_zero_iff]


theorem transverse_eq_deg_of_point (X) [IsTorsion X] :
    L.transverse X = L.H.deg X ↔ ∀ x : L.CompactPt, x.point X = 0 := by
  simp_rw [transverse_eq_deg_iff, compactLength_eq_zero_iff]
  exact ⟨fun h x => h _ x rfl, fun h _ x _ => h x⟩

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
