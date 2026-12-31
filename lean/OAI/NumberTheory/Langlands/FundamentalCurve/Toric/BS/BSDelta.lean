module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCall
public import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.Score.NormalizedD1
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.Probability.Langlands.CallSquare

/-!
# Displacement laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS

open Probability.Langlands
open _root_.MeasureTheory

variable (F G : BS A)

def delta := (G.s.npairLaw F.s).map (fun p => p.1 - p.2)

instance : IsProbabilityMeasure (F.delta G) := by
  let := G.s.isProbabilityMeasure_npairLaw F.s A.rk_pos
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

lemma bounded_delta : ∃ C, ∀ᵐ x ∂F.delta G, |x| ≤ C := by
  obtain ⟨a, _, f⟩ := F.bd.exists_inRange
  obtain ⟨b, _, g⟩ := G.bd.exists_inRange
  refine ⟨b+a, (ae_map_iff (by fun_prop) (by measurability)).mpr ?_⟩
  filter_upwards [(G.s.snd_nlaw F.s).quasiMeasurePreserving.ae f.ae_nlaw,
    (G.s.fst_nlaw F.s).quasiMeasurePreserving.ae g.ae_nlaw]
    with p ⟨f₁, f₂⟩ ⟨g₁, g₂⟩
  exact (abs_sub _ _).trans (add_le_add (abs_le.mpr ⟨g₁,g₂⟩) (abs_le.mpr ⟨f₁,f₂⟩))

lemma l2_delta : MemLp id 2 (F.delta G) := by
  obtain ⟨C,h⟩ := F.bounded_delta G
  exact MemLp.of_bound (by fun_prop) C (by simpa [Real.norm_eq_abs] using h)

lemma l1_delta : Integrable id (F.delta G) :=
  (F.l2_delta G).integrable (by norm_num)

lemma integrable_exp_delta (r : ℝ) :
    Integrable (fun x => Real.exp (r * x)) (F.delta G) := by
  obtain ⟨C,h⟩ := F.bounded_delta G
  refine (integrable_const (Real.exp (|r| * C))).mono' (by fun_prop) ?_
  filter_upwards [h] with x hx
  simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

private lemma delta_diffLaw :
    F.delta G = ENNReal.ofReal (rk (⊤ : A.Cut))⁻¹ • G.s.diffLaw F.s := by
  rw [delta, Score.npairLaw, Measure.map_smul _ (by fun_prop), Score.diffLaw]

lemma call_eq (t : ℝ) : F.call G t = callPayoff (F.delta G) t := by
  rw [delta_diffLaw, callPayoff_smul_measure, Score.callPayoff_diffLaw G.l1 F.l1,
    ENNReal.toReal_ofReal (inv_nonneg.mpr A.rk_pos.le), sup_comm]
  unfold call mean Score.nmean
  rw [sup_s, addConst_s]
  ring

lemma integral_delta : (∫ x, x ∂F.delta G) = G.mean - F.mean := by
  rw [delta_diffLaw, integral_smul_measure, Score.integral_id_diffLaw G.l1 F.l1,
    ENNReal.toReal_ofReal (inv_nonneg.mpr A.rk_pos.le), smul_eq_mul]
  unfold mean Score.nmean
  ring

lemma delta_neg : (F.delta G).map Neg.neg = G.delta F := by
  rw [delta_diffLaw, delta_diffLaw, Measure.map_smul _ (by fun_prop), Score.map_neg_diffLaw]

lemma d₁_delta : F.d₁ G = ∫ x, |x| ∂F.delta G := by
  rw [d₁_comm, d₁, Score.nd1_eq_integral, delta, integral_map (by fun_prop) (by fun_prop)]

lemma d_sq_delta : F.d G ^ 2 = ∫ x, x ^ 2 ∂F.delta G := by
  rw [d_comm, d, Score.nd2_sq_eq_integral, delta, integral_map (by fun_prop) (by fun_prop)]

lemma heat_delta (r : ℝ) :
    F.heat G r = ∫ x, Real.exp (r * x) ∂F.delta G := by
  rw [delta, integral_map (by fun_prop) (by fun_prop),
    ← (F.s.npairLaw_swap G.s).map_eq, integral_map (by fun_prop) (by fun_prop)]
  rfl

lemma heat_nonneg (r : ℝ) : 0 ≤ F.heat G r := by
  rw [heat_delta]
  exact integral_nonneg (fun _ => (Real.exp_pos _).le)

lemma call_zero_le : F.call G 0 ≤ F.d G := by
  refine le_trans ?_ (d₁_le ..)
  rw [call_eq, callPayoff, d₁_delta]
  apply integral_mono (integrable_hinge (l1_delta ..) _) (l1_delta ..).abs
  intro x
  dsimp; rw [sub_zero]
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma cost_int : IntegrableOn (F.call G) (Set.Ioi 0) := by
  rw [funext (F.call_eq G)]
  exact integrableOn_callPayoff (l2_delta ..) _

lemma cost_sq :
    F.d G ^ 2 = 2 * ((∫ t in Set.Ioi 0, F.call G t) + ∫ t in Set.Ioi 0, G.call F t) := by
  simp_rw [call_eq]
  rw [d_sq_delta, integral_sq_eq_callPayoff (l2_delta ..), delta_neg]
end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
