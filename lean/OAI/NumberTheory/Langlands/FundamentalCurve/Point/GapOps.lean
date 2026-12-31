module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.VisiblePP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.SatArrow

/-!
# Specialization gaps: cylinders and images
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Point

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} (x : Point R) {A : R.Bundle} (B : R.Bundle) {u v : A.Cut}

private theorem cont {F : AF R.G R.G} {r : ℝ} (s : F.Scales r) :
    Continuous (F.sub (X := A.gen)) := by
  suffices LipschitzWith ⟨r,s.nonneg⟩ (F.sub (X := A.gen)) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun _ _ => ?_
  rw [Sb.dist_eq, Sb.dist_eq]
  exact (s.sbDist_mul ..).le

private theorem transport (F : AF R.C R.C) (e : F.RightExact)
    (r : ℝ) (k : ∀ X, x (F X) = x X * r)
    {C : R.Bundle} (t : A.Cut → C.Cut) (ct : Continuous t)
    (i : IsoA (F A.obj) C.obj)
    (lift : ∀ {u}, A.Rational u → C.Rational (t u) ∧
      C.sat (t u) = i.hom.push (F.sub (A.sat u)))
    (hu : A.Visible u) (hv : A.Visible v) :
    x.spGap C (t u) (t v) = x.spGap A u v * r := by
  refine visible_pair (f := fun u v => x.spGap C (t u) (t v))
    (g := fun u v => x.spGap A u v * r) hu hv
    (x.continuous_spGap C (ct.comp continuous_fst) (ct.comp continuous_snd))
    ((x.continuous_spGap A continuous_fst continuous_snd).mul continuous_const) ?_
  intro u v hu hv
  rw [x.spGap_eq (lift hu).1 (lift hv).1, x.spGap_eq hu hv, (lift hu).2, (lift hv).2,
    x.read.gap_iso, ← x.read.gap_precomp e,
    (x.read.precomp e).gap_eq, x.read.gap_eq, k, k, sub_mul]

theorem spGap_right (hu : A.Visible u) (hv : A.Visible v) :
    x.spGap (A.tensor B) ((tRight B.gen).sub u) ((tRight B.gen).sub v) =
      x.spGap A u v * B.rank := by
  refine x.transport _ (R.rightExact_right B.obj) _ (fun X =>
    (x.tensor X B.obj).trans (congrArg _ (x.probe.apply_bundle B |>.trans (one_mul _))))
    _ (cont (tRight_scales _)) (.refl _) ?_ hu hv
  intro u hu
  rw [← Sb.tensor_top]
  exact ⟨hu.tensor B.rational_top, by
    rw [hu.sat_tensor B.rational_top, Bundle.sat_top, Sb.tensor_top]; simp⟩

theorem spGap_left (hu : A.Visible u) (hv : A.Visible v) :
    x.spGap (B.tensor A) ((tLeft B.gen).sub u) ((tLeft B.gen).sub v) =
      x.spGap A u v * B.rank := by
  refine x.transport _ (R.rightExact_left B.obj) _ (fun X =>
    (x.tensor B.obj X).trans ((mul_comm ..).trans
      (congrArg _ (x.probe.apply_bundle B |>.trans (one_mul _)))))
    _ (cont (tLeft_scales _)) (.refl _) ?_ hu hv
  intro u hu
  rw [← Sb.top_tensor]
  exact ⟨B.rational_top.tensor hu, by
    rw [B.rational_top.sat_tensor hu, Bundle.sat_top, Sb.top_tensor]; simp⟩

theorem spGap_push_clear (na : A.Neutral) (nb : B.Neutral) (f : Mor A.obj B.obj)
    (hu : A.Clear u) (hv : A.Visible v) :
    x.spGap B ((A.map B f).push u) ((A.map B f).push v) ≤ x.spGap A u v := by
  refine hv.induction (P := fun v => x.spGap B ((A.map B f).push u) ((A.map B f).push v) ≤
    x.spGap A u v) ?_ ?_
  · exact isClosed_le (x.continuous_spGap _ continuous_const (A.map B f).continuous_push)
      (x.continuous_spGap _ continuous_const continuous_id)
  · intro v hv
    rw [x.spGap_eq (hu.asRat.push B f) (hv.push B f), x.spGap_eq hu.asRat hv,
      hu.sat_push_clear na nb f]
    have l : f.push (A.sat v) ≤ _ := (hv.push B f).le_sat_iff.mpr
      (by rw [Bundle.fiber_push, hv.fiber_sat])
    exact (x.read.gap_triangle _ (f.push (A.sat v)) _).trans (by
      rw [readGap_of_le x l, add_zero]
      exact x.read.gap_push ..)


theorem spGap_iso (i : IsoA A.obj B.obj) (hu : A.Visible u) (hv : A.Visible v) :
    x.spGap B ((A.map B i.hom).push u) ((A.map B i.hom).push v) = x.spGap A u v := by
  let t := (A.map B i.hom).push
  have ct : Continuous t := Mor.continuous_push _
  refine visible_pair (f := fun u v => x.spGap B (t u) (t v))
    (g := fun u v => x.spGap A u v) hu hv
    (x.continuous_spGap B (ct.comp continuous_fst) (ct.comp continuous_snd))
    (x.continuous_spGap A continuous_fst continuous_snd) ?_
  intro u v hu hv
  have m := i.hom_isIso.satMono
  dsimp only [t]
  rw [x.spGap_eq (hu.push ..) (hv.push ..), x.spGap_eq hu hv,
    (hu.isSat_push B m).sat_eq, (hv.isSat_push B m).sat_eq, x.read.gap_iso]

end OAI.NumberTheory.Langlands.FundamentalCurve.Point
