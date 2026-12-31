module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Patina.Slide
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Approximation via two-sided shifts of cross tensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Patina

open TimeGroup CompactlySupported Filter Topology InnerProductSpace _root_.MeasureTheory
open scoped PTensor

attribute [local instance low] InnerProductSpace.complexToReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Harmonic G)

local notation "Fib" => H ⊗π[ℝ] H
local notation "Z" => TimeGroup G
local notation "F" z:max => (ContinuousLinearMap.restrictScalars ℝ (H.pull z))
local notation "π" => crossProj H.quat

local notation "Test" => C_c(Z, ℝ)
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def Hit (t : Fib) (b : Test) : Prop :=
  π t = -((2:ℝ)⁻¹ • graphOpR H b)

variable {H}

lemma hit_east {b d : Test} {t : Fib} (h : Hit H t b)
    (z : Z) (hd : ∀ w, d w = b (w * z⁻¹)) : Hit H (east H z t) d := by
  unfold Hit at *
  ext x
  rw [proj_east, h]
  change (F z) _ = _
  simp only [neg_apply, smul_apply, map_neg, map_smul, graphOpR_apply]
  rw [← (F z).integral_comp_comm (integrable_graph_weight b (H.continuous_pull x)),
    ← integral_mul_right_eq_self (fun w => d w • H.pull w x) z]
  simp only [hd, mul_inv_cancel_right, H.pull_mul, map_smul]
  rfl

private lemma enter {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (L : Submodule ℝ V) (c : IsClosed (L : Set V))
    (b : Test) {f : Z → V} (hf : Continuous f) (h : ∀ z, b z • f z ∈ L) :
    ∫ z, b z • f z ∂kappa G ∈ L := by
  let g (z : Z) : L := ⟨_, h z⟩
  have : CompleteSpace L := c.completeSpace_coe
  have i : Integrable g (kappa G) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (b.continuous.smul hf).subtype_mk h
    · apply b.hasCompactSupport.mono
      exact fun z hz h0 => hz (Subtype.ext (by simp [g, h0]))
  change ∫ z, L.subtypeL (g z) ∂kappa G ∈ L
  rw [L.subtypeL.integral_comp_comm i]
  exact Subtype.property _

private lemma tight {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {L : Submodule ℝ V} (c : IsClosed (L : Set V))
    {f : Z → V} (hf : Continuous f)
    (h : ∀ U ∈ 𝓝 (1:Z), ∃ d : Test, 0 ≤ d ∧ tsupport d ⊆ U ∧
      (∫ z, d z ∂kappa G) = 1 ∧ ∫ z, d z • f z ∂kappa G ∈ L) :
    f 1 ∈ L := by
  change f 1 ∈ (L : Set V)
  rw [← c.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨d,dd,sub,one,mem⟩ := h _ (hf.continuousAt (Metric.ball_mem_nhds (f 1) (half_pos hε)))
  refine ⟨_,mem, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  conv_lhs =>
    lhs
    rw [← one_smul ℝ (f 1), ← one, ← integral_smul_const]
  rw [dist_eq_norm_sub, ← integral_sub
    (integrable_graph_weight d continuous_const) (integrable_graph_weight d hf)]
  refine (norm_integral_le_of_norm_le
    (integrable_graph_weight d (f := fun _ => ε/2) continuous_const)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (dd z), ← dist_eq_norm_sub, dist_comm]
    by_cases e : d z = 0
    · simp [e]
    apply mul_le_mul_of_nonneg_left _ (dd z)
    exact (Metric.mem_ball.mp (sub (subset_tsupport _ e))).le
  · rw [integral_smul_const, one, one_smul]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
def see (K : Set Z) : Test →ₗ[ℝ] C(K, ℝ) where
  toFun b := ⟨_, b.continuous.comp continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {K : Set (TimeGroup G)} [CompactSpace K]

/-- Two shift averages agree in projected tensors and restricted profiles.
Consequently a closed subspace containing the averages on one side (and all
kernel pairs) must also contain the averages on the other side; if arbitrarily
tight averages are available, it contains the original pair. -/
lemma mingle {b : Test} {t : Fib} (hit : Hit H t b)
    (L : Submodule ℝ (Fib × C(K, ℝ))) (c : IsClosed (L : Set (Fib × C(K, ℝ))))
    (zero : ∀ t, π t = 0 → (t,0) ∈ L)
    (can : ∀ U ∈ 𝓝 (1:Z), ∃ (d : Test) (s : Fib), 0 ≤ d ∧
      tsupport d ⊆ U ∧ (∫ z, d z ∂kappa G) = 1 ∧ Hit H s d ∧
      ∀ y ∈ tsupport b, (east H y s, ⟨fun w => d (w.val * y⁻¹),
        d.continuous.comp (by fun_prop)⟩) ∈ L) :
    (t, see K b) ∈ L := by
  let f (z : Z) : Fib × C(K, ℝ) := (west H z t,
    ⟨fun w => b (z⁻¹ * w.val), b.continuous.comp (by fun_prop)⟩)
  have cf : Continuous f := (cont_west H t).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ (b.continuous.comp (by fun_prop)))
  have f1 : f 1 = (t, see K b) := by
    refine Prod.ext (west_one ..) (ContinuousMap.ext fun w => ?_)
    change b _ = b _
    simp
  rw [← f1]
  refine tight c cf (fun U hU => ?_)
  obtain ⟨d,s,d0,sub,one,fit,g⟩ := can U hU
  refine ⟨d,d0,sub,one,?_⟩
  let k (y : Z) : Fib × C(K, ℝ) := (east H y s,
    ⟨fun w => d (w.val * y⁻¹), d.continuous.comp (by fun_prop)⟩)
  have ck : Continuous k := (cont_east H s).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ (d.continuous.comp (by fun_prop)))
  let v := ∫ z, d z • f z ∂kappa G
  let u := ∫ z, b z • k z ∂kappa G
  have mem : u ∈ L := enter L c b ck fun z => by
    by_cases e : b z = 0
    · simp [e]
    exact L.smul_mem _ (g z (subset_tsupport _ e))
  have same : v.2 = u.2 := by
    ext w
    let h := (ContinuousMap.evalCLM ℝ (M := ℝ) w).comp (ContinuousLinearMap.snd ℝ (Fib) _)
    change h (∫ z, d z • f z ∂kappa G) = h (∫ z, b z • k z ∂kappa G)
    rw [← h.integral_comp_comm (integrable_graph_weight d cf),
      ← h.integral_comp_comm (integrable_graph_weight b ck)]
    simp only [map_smul]
    change ∫ z, d z * b (z⁻¹ * w.val) ∂kappa G = ∫ y, b y * d (w.val * y⁻¹) ∂kappa G
    rw [← integral_mul_left_eq_self _ w.val, ← integral_inv_eq_self]
    simp [mul_comm]
  have eq : π v.1 = π u.1 := by
    ext x
    let h := ((ContinuousLinearMap.apply ℝ H x).comp π).comp
      (ContinuousLinearMap.fst ℝ _ C(K, ℝ))
    change h (∫ z, d z • f z ∂kappa G) = h (∫ z, b z • k z ∂kappa G)
    rw [← h.integral_comp_comm (integrable_graph_weight d cf),
      ← h.integral_comp_comm (integrable_graph_weight b ck)]
    simp only [map_smul]
    change ∫ z, d z • π (west H z t) x ∂kappa G = ∫ z, b z • π (east H z s) x ∂kappa G
    simp only [proj_west, proj_east]
    conv_lhs => arg 2; ext z; rw [← map_smul (π t)]
    rw [(π t).integral_comp_comm (integrable_graph_weight d (H.continuous_pull x)),
      ← graphOpR_apply, ← graphOpR_apply]
    unfold Hit at hit fit
    rw [hit,fit]
    simp
  change v ∈ L
  rw [show v = (v.1 - u.1,0) + u from Prod.ext (sub_add_cancel ..).symm
    (same.trans (zero_add _).symm)]
  exact L.add_mem (zero _ (by rw [map_sub,eq,sub_self])) mem

end OAI.NumberTheory.Langlands.HeckeLFunctions.Patina
