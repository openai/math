module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Bridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox.LowAge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Fixed-cut and step crossing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L} {A : R.Bundle}
variable (e : LowBox L) (t : Tape P L) (w : ℝ) (i : PIndex P)


theorem of_le {Y : (e.lo t w i).Cut} {Z : (A.tensor (e.hi t w)).Cut}
    {x : Probe A} {c : ℝ} (hc : 0 ≤ c)
    (le : e.thru t w i Z ≤ lift i.2.1 e.d A _ Y (x.rep e.d i)) :
    e.Cost t w i Y Z x c := by
  rw [Cost, PPoint.scaledGap, Place.Eval.gap, inf_eq_left.mpr le, sub_self, zero_div]
  exact hc

/-- Test the crossing in coordinates with reduction on right factor. -/
theorem thru_le {Z : (A.tensor (e.hi t w)).Cut}
    {Z' : (A.tensor (e.lo t w i)).Cut}
    (le : (A.obj ◁ₐ e.arrow t w i).push ((P.spec i.2.1).spTensor (depthLo i.2.1 e.d) 0 A (e.hi t w) Z) ≤
      (P.spec i.2.1).spTensor (depthLo i.2.1 e.d) 0 A (e.lo t w i) Z') :
    e.thru t w i Z ≤ P.spDepth i.2.1 e.d _ Z' := by
  let r := tAssoc A.obj (e.lo t w i).obj ((P.place i.2.1).window (depthLo i.2.1 e.d) 0)
  unfold thru arrow
  change (_ ≫ₐ _ ≫ₐ _).push _ ≤ _
  rw [Mor.seq_push, Mor.seq_push]
  apply le_trans (r.inv.push_mono le)
  unfold Specialization.spTensor
  rw [← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

theorem fixed [SpCylAPI] [(P.spec i.2.1).Good]
    (Y : (e.lo t w i).Cut) (X : A.Cut) {c : ℝ} (hc : 0 ≤ c) :
    e.Cost t w i Y ((tRight (e.hi t w).gen).sub X) (.cut fun _ => X) c := by
  apply of_le _ _ _ _ hc
  apply le_sup_of_le_right
  rw [Probe.rep]
  unfold PrimePlaces.spDepth PrimePlaces.sp
  rw [← Specialization.sp_lft, Sb.tensor_top]
  apply thru_le
  have h := (SpCylAPI.family (P.spec i.2.1) (depthLo i.2.1 e.d) 0 A (e.hi t w)).natural
    (e.lo t w i) (e.arrow t w i) X ⊤
  rw [AF.sub_top, inf_top_eq] at h
  exact h.le.trans inf_le_left

omit i e t w in
private theorem lft_ker (v : R.Place) (a b c d : ℝ) (A B : R.Bundle) :
    v.lft a b A B (v.slide a b c d A.obj).ker =
      (v.slide a b c d (A.tensor B).obj).ker := by
  unfold Place.slide
  rw [← Place.lftMap_ker, Place.lftMap_window]
  simp only [tMap_aid]
  rfl

theorem step (vt : (t.amplify A).Valid) (hp : i.2.1 ∈ t.uses)
    (Y : (e.lo t w i).Cut) (x : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    e.Cost t w i Y ((t.amplify A).ageGeneric e.B w (min x e.B.age))
      (.mark ((x - e.h)*e.B.band.lower)) c := by
  let r := (x - e.h)*e.B.band.lower
  let q := min e.d (max r 0)
  apply of_le _ _ _ _ hc
  apply le_sup_of_le_right
  rw [Probe.rep, PrimePlaces.projDepth, lft_ker]
  by_cases h : 0 < q
  · exact e.age_prefix vt hp w (min_le_right ..) h (by
      rcases le_total x e.B.age with hx|hx
      · rw [min_eq_left hx]
        exact (min_le_right ..).trans (max_le le_rfl
          ((lt_max_iff.mp (show 0 < max r 0 from h.trans_le (min_le_right ..))).resolve_right (lt_irrefl _)).le)
      · rw [min_eq_right hx]
        exact (min_le_left ..).trans e.le)
  · have hq : 0 ≤ depthLo i.2.1 q :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (deltaPrime_positive _).le)
    rw [Place.slide_zero _ ((depthLo_nonpos _ e.nonneg).trans hq) le_rfl hq, Mor.ker_zero]
    exact le_top

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox
