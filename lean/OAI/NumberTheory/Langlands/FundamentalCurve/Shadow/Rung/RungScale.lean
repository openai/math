module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungPointTool
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungMotion

/-!
# Points: translations of depth, window rank and tangent
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

open Dial TimeGroup

variable [Stations L] [L.CompactLaws] [SlopeKit B.R]
variable {L}

theorem scale_tr (p : L.Pt) (z : L.Z) (hf : (s L).rat f) :
    (∀ t, (s L).q p (scale z * t) ((s L).tr z f) = (s L).q (z • p) t f) ∧
    (s L).depth p ((s L).tr z f) = ↑(scale z) * (s L).depth (z • p) f := by
  obtain ⟨u,h,rfl⟩ := hf
  rw [tr_lift]
  let m := L.D.translate false z
  exact (tracks_based m.toBasedAddMap (coherent_speed p)
    (speed_translate (Stations.acts (L := L)) p z) h).scale
    (scale_pos z) (Stations.reads _ h) (Stations.reads _ (m.rat_arrow _ h))


theorem tan_tr (p : L.Pt) (z : L.Z) (hf : (s L).StrictAt (z • p) f) :
    (s L).tan p ((s L).tr z f) = (s L).tan (z • p) f := by
  have k : (s L).StrictAt p ((s L).tr z f) :=
    ⟨rat_tr z hf.rat,by rw [(scale_tr p z hf.rat).2]
                        exact mul_nonneg (EReal.coe_nonneg.mpr (scale_pos z).le) hf.ok⟩
  have a := clear_tan hf
  symm
  rw [tan_eq k a]
  have b : (s L).rat ((s L).tan (z • p) f - f) := by
    rw [sub_eq_add_neg]
    exact rat_add a.rat (rat_neg hf.rat)
  have c := tr_add z b hf.rat
  rw [sub_add_cancel,tr_clear z a] at c
  have d := (scale_tr p z b).1 0
  rwa [mul_zero, (tan_eq hf a).mp rfl, ← sub_eq_iff_eq_add.mpr c] at d

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
