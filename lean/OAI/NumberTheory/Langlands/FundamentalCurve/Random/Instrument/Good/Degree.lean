module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Instrument.Growth
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Section degree
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Filter Topology
open scoped RankMetric

namespace Instrument.Good

variable {T L H : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L] [CutOK L] [Infinite T]
  {I : Instrument T L H} (good : I.Good)
variable {h k : H} {x : T} {a : L} {Y Z : T → L}
include good

omit [CutOK L] [Infinite T] in
private theorem val_eq (a) :
    I.val a = ⨅ d, (↑(I.balance (I.center d) (fun _ => a) a) : EReal) := by
  simp only [val, balance, good.wt_center]

private theorem val_le (h a) :
    I.val a ≤ ↑(I.balance h (fun _ => a) a) := by
  rw [good.val_eq]
  refine iInf_le_of_le (I.wt h + 1) (EReal.coe_le_coe_iff.mpr
    (good.balance_anti (by rw [good.wt_center]; omega) (fun _ => le_rfl)))

private theorem tendsto_val (a) :
    Tendsto (fun h => (↑(I.balance h (fun _ => a) a) : EReal))
      (comap I.wt atTop) (𝓝 (I.val a)) := by
  refine tendsto_order.mpr ⟨fun _ hl => Eventually.of_forall (fun h =>
    hl.trans_le (good.val_le h a)), ?_⟩
  intro b hb
  rw [gt_iff_lt, good.val_eq, iInf_lt_iff] at hb
  obtain ⟨d, hd⟩ := hb
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop d)] with h hh
  have l : I.wt (I.center d) < I.wt h := by rw [good.wt_center]; exact hh
  exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (good.balance_anti l (fun _ => le_rfl))) hd

private theorem realizes : ∃ D : Degree L, ∀ a, D a = I.val a := by
  have nt (a) : I.val a ≠ ⊤ :=
    ((good.val_le (I.center 0) a).trans_lt (EReal.coe_lt_top _)).ne
  refine ⟨⟨I.val, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · have e (h) : I.mass h (fun _ => ⊥) = 0 := good.mass_bot _
    simp [val, e]
  · obtain ⟨c, hc⟩ := good.mass_center_top
    refine ((EReal.bot_lt_coe c).trans_le (le_iInf fun d => ?_)).ne'
    rw [EReal.coe_le_coe_iff, le_sub_iff_add_le, add_comm]
    exact hc d
  · refine ⟨I.mass (I.center 0) ⊤, fun a => (good.val_le (I.center 0) a).trans ?_⟩
    rw [EReal.coe_le_coe_iff, balance, good.wt_center, Int.cast_zero, zero_mul, sub_zero]
    exact good.mass_mono _ le_top
  · intro a b
    have : (comap I.wt atTop).NeBot :=
      comap_neBot_iff_frequently.mpr (Eventually.of_forall (fun d => ⟨_, good.wt_center d⟩)).frequently
    have t := (EReal.continuousAt_add (.inl (nt (a ⊔ b))) (.inr (nt (a ⊓ b)))).tendsto.comp
      ((good.tendsto_val (a ⊔ b)).prodMk_nhds (good.tendsto_val (a ⊓ b)))
    apply ge_of_tendsto' t
    intro h
    apply (add_le_add (good.val_le h a) (good.val_le h b)).trans
    simp only [Function.comp_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [balance, balance, balance, balance, sub_add_sub_comm, sub_add_sub_comm _ _ (I.mass h _),
      ← mul_add, ← mul_add, rk_sup_add_rk_inf]
    exact sub_le_sub (good.mass_super h _ _) le_rfl
  · let := Ranked.metricSpace L
    refine upperSemicontinuous_iInf fun d =>
      continuous_coe_real_ereal.comp_upperSemicontinuous ?_ (fun _ _ e => EReal.coe_le_coe_iff.mpr e)
    simp only [sub_eq_add_neg]
    exact ((good.mass_usc _).comp (continuous_pi fun _ => continuous_id)).add
      ((continuous_const.mul continuous_rk).neg.upperSemicontinuous)

theorem degree_val (a) : I.degree a = I.val a := by
  rw [degree, dite_eq_left good.realizes]
  exact good.realizes.choose_spec a

theorem degree_le (h a) : I.degree a ≤ ↑(I.balance h (fun _ => a) a) :=
  (good.degree_val a).trans_le (good.val_le h a)

theorem degree_tendsto (a) :
    Tendsto (fun h => (↑(I.balance h (fun _ => a) a) : EReal))
      (comap I.wt atTop) (𝓝 (I.degree a)) := by rw [good.degree_val]; exact good.tendsto_val a

end Instrument.Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Random
