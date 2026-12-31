module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Blend
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.Panel
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Pan.Batter
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Pan.Foelner
import OAI.NumberTheory.Langlands.Panel.PanelRuleBasic
import OAI.NumberTheory.Langlands.UFrame.ScaleMap.ScaleAction
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Blending with pages

A Blend into a scaled ultralimit, with the panel carried over by taking
the same limits.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
  {Ω : Type} (P : Panel Ω C D)

private theorem algebraic : P.action.Algebraic := by
  intro x y h X
  cases h with
  | idem p x t => exact P.laws.idem p x t X
  | lower p q h hst => exact P.laws.lower p q h hst X
  | comm p x y s t => exact P.laws.comm p x y s t X
  | gate_one => exact P.laws.gate_one X
  | gate_mul e e' => exact P.laws.gate_mul e e' X
  | gate_proj p x t e => exact P.laws.gate_proj p x t e X

private theorem prices :
    ∃ L : Panel.Law Ω, L.rate = P.rate ∧ P.action.Prices L := by
  let L : Panel.Law Ω :=
    { rate := P.rate
      rate_nonneg := P.rate_nonneg
      pair := fun p x y => (P.rank_pair p x y).choose
      prob := fun p x y => (P.rank_pair p x y).choose_spec.1
      mom := fun p x y => (P.rank_pair p x y).choose_spec.2.1 }
  refine ⟨L, rfl, ?_⟩
  intro w r h X
  induction h with
  | single p x t => exact P.rank_proj p x t X
  | pair p x y s t => exact (P.rank_pair p x y).choose_spec.2.2 s t X
  | @compl w r h ih =>
    rw [Panel.Action.eval, AT.sub_app, AT.id_app, Length.rk,
      ((algebraic P).idem h X).range_compl, mul_sub, mul_one,
      eq_sub_iff_add_eq, ← ih, Length.ker_add_rk, P.len_J]

variable [Serre.Available.{0}]

private theorem scale {ι : Type} (U : UFrame ι) (k : ι → ℝ) (hk : ∀ i, 0 < k i) :
    ∃ Q : Panel Ω (U.rankScale k hk (fun _ => C)).cat
        (U.rankScale k hk (fun _ => D)).cat,
      Q.rate = P.rate := by
  obtain ⟨L, e, h⟩ := prices P
  let m := U.scaleMap k hk (fun _ => P.J)
    (fun _ => AF.scales_one_iff.mpr ⟨P.exactJ, P.len_J⟩)
  exact ⟨(m.thread.action fun _ => P.action).panel m.scales
    (m.thread.algebraic (fun _ => algebraic P)) (m.prices _ fun _ => h), e⟩

public theorem mixer (M : Type) [AddCommGroup M] :
    ∃ (C' D' : Ac.{0}) (_ : Abel C') (_ : Measured C') (_ : Abel D') (_ : Measured D')
      (_ : Blend M C C') (P' : Panel Ω C' D'), P'.rate = P.rate := by
  obtain ⟨U, h⟩ := Pan.exists_foelner M
  obtain ⟨P', e⟩ := scale P U Pan.k Pan.pos
  obtain ⟨B⟩ := Pan.exists_blend (C := C) U h
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, B, P', e⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
