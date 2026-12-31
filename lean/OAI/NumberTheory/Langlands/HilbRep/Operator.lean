module

public import OAI.NumberTheory.Langlands.HilbRep.ASmooth
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.NumberTheory.Langlands.HilbRep.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth families in operator norm
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

local notation "A" => ArchGL n F

open LieAlg

variable (π : HilbRep (MGL n (Adele F)))
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma path_integral (v : π.ASmooth) (X : LieAlg A) (t : ℝ) :
    (∫ s in (0:ℝ)..t, π.arch.ρ (exp (s • X)) (π.aVal (π.adρ X v))) =
      π.arch.ρ (exp (t • X)) (π.aVal v) - π.aVal v := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => π.arch.ρ (exp (r • X)) (π.aVal v))
      (π.arch.ρ (exp (s • X)) (π.aVal (π.adρ X v))) s := by
    have h : HasDerivAt (fun r : ℝ => π.arch.ρ (exp (s • X))
        (π.arch.ρ (exp (r • X)) (π.aVal v)))
        (π.arch.ρ (exp (s • X)) (π.aVal (π.adρ X v))) (s - s) := by
      rw [sub_self]
      exact ((π.arch.ρ _).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
        (π.arch.hasDerivAt_dρ X v.val)
    have hd := h.comp_sub_const s s
    convert hd using 1
    funext r
    rw [← ρ_mul, ← exp_add_smul, add_sub_cancel]
  have hc : Continuous (fun s : ℝ => π.arch.ρ (exp (s • X)) (π.aVal (π.adρ X v))) :=
    (π.arch.continuous_ρ _).comp (continuous_exp.comp (continuous_id.smul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable ..), zero_smul, exp_zero, ρ_one]

/-- Continuity of the action on a smooth family, in operator norm. -/
lemma continuous_ρ_comp_arch (hu : π.Unitary) (T : E →L[ℂ] π.ASmooth) :
    Continuous (fun g : A => (π.arch.ρ g).comp (π.aVal.comp T)) := by
  let f (g : A) := (π.arch.ρ g).comp (π.aVal.comp T)
  let d : LieAlg A →ₗ[ℝ] (E →L[ℂ] π) :=
    { toFun X := π.aVal.comp ((π.adρ X).comp T)
      map_add' X Y := by
        refine ContinuousLinearMap.ext fun x => ?_
        change (π.arch.dρ (X+Y) (T x).val).val = _
        rw [dρ_add]
        rfl
      map_smul' c X := by
        refine ContinuousLinearMap.ext fun x => ?_
        change (π.arch.dρ (c • X) (T x).val).val = _
        rw [dρ_smul]
        rfl }
  have h (g : A) (X) : ‖f (g * exp X) - f g‖ ≤ ‖d X‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have hi := π.path_integral (T x) X 1
    rw [one_smul] at hi
    change ‖π.arch.ρ _ (π.aVal (T x)) - π.arch.ρ g (π.aVal (T x))‖ ≤ _
    have ha : π.arch.Unitary := fun _ _ => hu _ _
    rw [ρ_mul, ← map_sub, ha, ← hi]
    apply le_trans _ ((d X).le_opNorm x)
    simpa only [sub_zero, abs_one, mul_one] using!
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := 1) (fun s _ => le_of_eq (ha (exp (s • X)) (d X x)))
  refine continuous_iff_continuousAt.mpr fun g => ?_
  change Tendsto f (𝓝 g) (𝓝 (f g))
  have ht : Tendsto (fun a => g⁻¹ * a) (𝓝 g) (𝓝 1) := by
    simpa using! (continuous_const.mul continuous_id' : Continuous fun a => g⁻¹ * a).tendsto g
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun a => ‖d (log (g⁻¹ * a))‖) ?_ ?_
  · filter_upwards [ht.eventually eventually_exp_log] with a ha
    simpa [ha] using h g (log (g⁻¹ * a))
  · simpa using! (d.continuous_of_finiteDimensional.tendsto _).comp
      (eventually_continuousAt_log.self_of_nhds.tendsto.comp ht) |>.norm

/-- Stronger than strong differentiability here: derivative in operator norm. -/
lemma hasDerivAt_ρ_comp (hu : π.Unitary) (T : E →L[ℂ] π.ASmooth) (X : LieAlg A) :
    HasDerivAt (fun t : ℝ => (π.ρ (ofArch (exp (t • X)))).comp (π.aVal.comp T))
      (π.aVal.comp ((π.adρ X).comp T)) 0 := by
  let c : E →L[ℂ] π := π.aVal.comp T
  let d (t : ℝ) : E →L[ℂ] π :=
    (π.ρ (ofArch (exp (t • X)))).comp (π.aVal.comp ((π.adρ X).comp T))
  have hd : Continuous d := (π.continuous_ρ_comp_arch hu ((π.adρ X).comp T)).comp
    (continuous_exp.comp (continuous_id.smul continuous_const))
  have he (t : ℝ) :
      (π.ρ (ofArch (exp (t • X)))).comp (π.aVal.comp T) =
        (∫ s in (0:ℝ)..t, d s) + c := by
    rw [← sub_eq_iff_eq_add]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.intervalIntegral_apply (hd.intervalIntegrable ..)]
    exact (π.path_integral (T x) X t).symm
  simp_rw [he]
  have h := intervalIntegral.integral_hasDerivAt_right
    (hd.intervalIntegrable 0 0) hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  have : d 0 = π.aVal.comp ((π.adρ X).comp T) := by
    unfold d
    rw [zero_smul, exp_zero, map_one, map_one]
    rfl
  rw [← this]
  exact h.add_const c

lemma continuous_ρ_comp (hu : π.Unitary) (T : E →L[ℂ] π.ASmooth)
    (h : ∀ᶠ k : FinGL n F in 𝓝 1, ∀ x, π.aρ k (T x) = T x) :
    Continuous (fun g => (π.ρ g).comp (π.aVal.comp T)) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  let k (x : G) := MGL.finite (g⁻¹ * x)
  have hc : Continuous k := continuous_finite.comp (continuous_const.mul continuous_id)
  have ht : Tendsto k (𝓝 g) (𝓝 1) := by simpa [k] using hc.tendsto g
  let a (x : G) := MGL.arch (g⁻¹ * x)
  have ha : Continuous a := continuous_arch.comp (continuous_const.mul continuous_id)
  have he : Continuous (fun x =>
      (π.ρ g).comp ((π.ρ (ofArch (a x))).comp (π.aVal.comp T))) :=
    continuous_const.clm_comp ((π.continuous_ρ_comp_arch hu T).comp ha)
  refine he.continuousAt.congr ?_
  filter_upwards [ht.eventually h] with x hx
  refine ContinuousLinearMap.ext fun v => ?_
  change π.ρ g (π.ρ _ (π.aVal (T v))) = π.ρ x (π.aVal (T v))
  conv_lhs => rw [← hx v, aVal_aρ, ← ρ_mul _ (ofArch _)]
  rw [show ofArch (a x) * (k x : G) = g⁻¹ * x from ofArch_mul_finite _, ← ρ_mul,
    mul_inv_cancel_left]

end OAI.NumberTheory.Langlands.HilbRep
