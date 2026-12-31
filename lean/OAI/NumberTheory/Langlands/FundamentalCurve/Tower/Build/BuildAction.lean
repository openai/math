module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Build.BuildTransport

/-!
# Degree transforms under product action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Build

variable [Backdrop] [B.Valid] [T.Valid] (e : T.Active y) [e.Valid]

include e

theorem d_act_rest (z : J → T.Z) (hz : z y = 1) (p : (T.prod J).pred X) :
    T.d y (T.act z p) = T.d y p := by
  refine transport_d e _ ?_ ?_ p
  · intro g X q
    have : T.here y g * z = z * T.here y g := by
      funext j
      by_cases h : j = y
      · subst j
        simp [hz]
      · simp [h]
    rw [actAt_eq, ← RightAct.act_mul_app, this, RightAct.act_mul_app]
  · intro X q
    exact (T.product.act_axis z y q).trans (by rw [hz,RightAct.act_one_app];rfl)

theorem d_act_at (g : T.Z) (p : (T.prod J).pred X) :
    T.d y (T.actAt y g p) = (TimeGroup.scale g : EReal) * T.d y p := by
  obtain ⟨A,ha,-⟩ := HaveAtlas.valid T
  rw [← d_cut e, ← d_cut e p, (tape e).act]
  exact (e.front_good A).sectionLaws.d_act ((tape e).core p) g

theorem d_act (z : J → T.Z) (p : (T.prod J).pred X) :
    T.d y (T.act z p) = (TimeGroup.scale (z y) : EReal) * T.d y p := by
  let zz := (T.here y (z y))⁻¹ * z
  have he : T.act z p = T.act zz (T.actAt y (z y) p) := by
    rw [actAt_eq, ← RightAct.act_mul_app, mul_inv_cancel_left]
  rw [he,d_act_rest e zz (by simp [zz]),d_act_at e]

end Build
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
