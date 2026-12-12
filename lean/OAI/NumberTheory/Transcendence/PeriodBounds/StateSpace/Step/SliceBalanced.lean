module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionModerate

/-!
# Balanced generation via turns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace TurnAux

variable [Digit]

open Matrix

lemma quantize (x : ℝ) : ∃ u : ℕ → ℤ, Tendsto (fun n => (u n : ℝ) / tick n) atTop (𝓝 x) := by
  have t : Tendsto (fun n : ℕ => tick n) atTop atTop := by
    simp only [tick, zpow_natCast]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast Digit.prime.one_lt)
  refine ⟨fun n => ⌊x⁺ * tick n⌋₊ - (⌊x⁻ * tick n⌋₊ : ℤ), ?_⟩
  simp only [Int.cast_sub, Int.cast_natCast, sub_div]
  simpa only [posPart_sub_negPart, Function.comp_def] using
    ((tendsto_nat_floor_mul_div_atTop (posPart_nonneg x)).comp t).sub
    ((tendsto_nat_floor_mul_div_atTop (negPart_nonneg x)).comp t)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Ω" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

lemma balance
    (P : Ω → Prop)
    (tick_ok : ∀ c, P (tickDiag c))
    (int_ok : ∀ h : Matrix _ _ ℤ, IsUnit h.det → P (h.map Int.cast))
    (mul_ok : ∀ {g h : Ω}, g.det ≠ 0 → h.det ≠ 0 → P g → P h → P (g*h))
    (closed : ∀ {u : ℕ → Ω} {g}, g.det ≠ 0 → Tendsto u atTop (𝓝 g) →
      (∀ n, P (u n)) → P g)
    {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    P (fromBlocks g 0 0 g⁻¹) := by
  rw [← triple hg]
  suffices ∀ g, P (turn g) by
    refine mul_ok ?_ (turn_det _) (mul_ok (turn_det _) (turn_det _) (this _) (this _)) (this _)
    rw [det_mul]; exact mul_ne_zero (turn_det _) (turn_det _)
  intro f
  choose u hu using fun i j => quantize (f i j)
  let v (n : ℕ) : Matrix ι ι ℤ := of fun i j => u i j n
  have q : Tendsto (fun n : ℕ => (tick n)⁻¹ • (v n).map Int.cast) atTop (𝓝 f) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simpa only [Matrix.smul_apply, smul_eq_mul, ← div_eq_inv_mul, Matrix.map_apply, v, of_apply]
      using hu i j
  refine closed (turn_det _) (continuous_turn.continuousAt.tendsto.comp q) fun n => ?_
  rw [Function.comp_apply, scale _ (-n), tick_neg, inv_inv, smul_inv_smul₀ (tick_ne _)]
  refine mul_ok ?_ (tickDiag_det _) (mul_ok (tickDiag_det _) (turn_det _) (tick_ok _) ?_) (tick_ok _)
  · rw [det_mul]; exact mul_ne_zero (tickDiag_det _) (turn_det _)
  let h : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks (-v n) (-1) 1 0
  have cast : turn ((v n).map Int.cast) = h.map Int.cast := by
    ext (i|i) (j|j) <;> simp [h, turn, one_apply]
  rw [cast]
  exact int_ok h ((isUnit_iff_isUnit_det _).mp
    (IsUnit.of_mul_eq_one _ (show h * fromBlocks 0 1 (-1) (-v n) = 1 by
      simp [h, fromBlocks_multiply])))

lemma commute [ActionFacts] [GradeFacts] {A : Arena} [A.FlagInterpolation] [A.Fold] {t u : Therm}
    {f : StateSpace A t ι → StateSpace A u ι} (F : StateSpace A t (ι ⊕ ι) → StateSpace A u (ι ⊕ ι))
    (hc : Continuous F) (tensor : ∀ x y, F (x.tensor y) = (f x).tensor (f y))
    (tick_ok : ∀ c x, F (act (tickDiag c) x) = act (tickDiag c) (F x))
    (int_ok : ∀ h : Matrix _ _ ℤ, IsUnit h.det → ∀ x,
      F (act (h.map Int.cast) x) = act (h.map Int.cast) (F x))
    {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x : StateSpace A t ι) :
    f (x.act g) = (f x).act g := by
  let P (g : Ω) := ∀ x, F (act g x) = (F x).act g
  have h : P (fromBlocks g 0 0 g⁻¹) := by
    refine balance P tick_ok int_ok ?_ ?_ hg
    · intro g h hg hh pg ph z
      rw [act_mul hg hh, act_mul hg hh, pg, ph]
    intro v g hg hv hp z
    exact tendsto_nhds_unique_of_eventuallyEq
      (hc.continuousAt.tendsto.comp
        ((continuousAt_act (g,z) hg).tendsto.comp (hv.prodMk_nhds tendsto_const_nhds)))
      ((continuousAt_act (g,F z) hg).tendsto.comp (hv.prodMk_nhds tendsto_const_nhds))
      (Eventually.of_forall fun n => hp n z)
  simpa only [tensor, act_tensor hg (show g⁻¹.det ≠ 0 by simp [hg]), gradeQ_tensor]
    using congrArg gradeQ (h (x.tensor x))

end TurnAux

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
