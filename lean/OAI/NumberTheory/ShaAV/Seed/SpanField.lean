module

public import OAI.NumberTheory.ShaAV.Seed.SpanConfig
public import OAI.NumberTheory.ShaAV.AV.Act
import OAI.NumberTheory.ShaAV.Metric.Height
public import OAI.NumberTheory.ShaFiniteness.Pad.API

/-!
# Field cost and displacement of a move

To move by g, one uses only K and gK (not a normal closure). Root
discriminant and log-degree costs are controlled accordingly.
-/

@[expose] public section
noncomputable section

namespace SAV.Span.Config

open OAI.NumberTheory.ShaFiniteness Real OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Module

variable {X : AV} {F : Amb} {hF : X.Defined F} (c : Config hF)

def field (g : fixer F) : Amb :=
  c.K ⊔ c.K.map g.val.toRingHom.toRatAlgHom

instance (g : fixer F) : NumberField (c.field g) := by
  unfold field
  infer_instance

lemma le_field (g : fixer F) : c.K ≤ c.field g := le_sup_left

lemma defined (g : fixer F) : X.Defined (c.field g) :=
  c.hK.mono (c.le_field g)

lemma rat_shift (g : fixer F) : X.Rat (c.field g) (c.shift g) :=
  (X.auto_defined_of_le hF (c.le.trans (c.le_field g))).mp
    ((c.uDef.mono le_sup_left).sub_twist ((c.uDef.act g).mono le_sup_right))

lemma gal_cov (g : fixer F) {f : X → ℂ} (hf : Covariant X.act c.K f) :
    Covariant X.act (c.field g) (X.gal g.val f) := by
  intro a ha
  let b := g.val⁻¹ * (a * g.val)
  have hb : Fixes b c.K := by
    intro x hx
    have ge : c.K.map g.val.toRingHom.toRatAlgHom ≤ c.field g := le_sup_right
    have : g.val x ∈ c.field g := ge ⟨x,hx,rfl⟩
    change g.val.symm (a (g.val x)) = x
    rw [ha _ this, RingEquiv.symm_apply_apply]
  have sa := (c.defined g).pv ha
  have sb := c.hK.pv hb
  have sg := hF.pv g.property
  have hfb : X.gal b f = f := sb.gal_eq_iff.mpr (hf b hb)
  apply sa.gal_eq_iff.mp
  rw [← sa.gal_mul sg, ← show g.val * b = a * g.val from mul_inv_cancel_left ..,
    sg.gal_mul sb, hfb]

lemma field_cost [Pads] (g : fixer F) :
    adelicCost (c.field g) ≤ 4 * c.L ∧ log (finrank ℚ (c.field g)) ≤ 4 * c.L := by
  have disc : rdLog (c.field g) ≤ rdLog c.K + rdLog c.K := by
    unfold field
    exact (Pads.rdLog_sup ..).trans_eq (by rw [Pads.rdLog_map])
  -- Cf. the degree calculations in ShaFiniteness.Seed.Sizes
  have deg : log (finrank ℚ (c.field g)) ≤ 2 * log (finrank ℚ c.K) := by
    rw [two_mul,
      ← log_mul (Nat.cast_pos.mpr finrank_pos).ne' (Nat.cast_pos.mpr finrank_pos).ne',
      ← Nat.cast_mul]
    apply log_le_log (Nat.cast_pos.mpr finrank_pos)
    apply Nat.cast_le.mpr
    unfold field
    exact (c.K.finrank_sup_le _).trans_eq (congrArg (finrank ℚ c.K * ·)
      (c.K.equivMap _).toLinearEquiv.finrank_eq.symm)
  have nn : 0 ≤ log (finrank ℚ (c.field g)) := log_nonneg (Nat.one_le_cast.mpr finrank_pos)
  have cost := c.cost
  have sq : (1 + log (finrank ℚ (c.field g)))^2 ≤ (2 * (1 + log (finrank ℚ c.K)))^2 := by
    gcongr
    linarith only [deg]
  have bound : adelicCost (c.field g) ≤ 4 * c.L := by
    unfold adelicCost at cost ⊢
    linarith only [disc, cost, sq, rdLog_nonneg c.K]
  refine ⟨bound, le_trans ?_ bound⟩
  unfold adelicCost
  nlinarith only [nn, rdLog_nonneg (c.field g)]

lemma shift_height [NumberField F] [X.Standard] [X.Algebraic] [MetricKit] (g : fixer F) :
    X.height (c.shift g) ≤ 4 := by
  obtain ⟨M,hM,hk⟩ := c.killed
  have hu : X.Rat alg (X.act g.val c.u) := (X.auto_smooth_iff hF).mp
    (((X.auto_smooth_iff hF).mpr c.uAlg).act g)
  have eq : M • c.shift g = M • (c.u - X.act g.val c.u) := by
    rw [shift, c.T.act_apply, smul_sub, smul_add, hk g, zero_add, smul_sub, X.auto_act]
  rw [X.height_eq_of_nsmul hM (c.rat_shift g).alg (X.defined_alg.rat_sub c.uAlg hu) eq]
  apply (X.height_sub_le c.uAlg hu).trans
  rw [(hF g.property).height_act c.uAlg]
  linarith only [c.uHeight]

end SAV.Span.Config
