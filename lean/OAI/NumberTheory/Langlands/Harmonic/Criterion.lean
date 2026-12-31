module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Divisor
public import OAI.NumberTheory.Langlands.Schatten.TC

/-!
# Real pairing criterion and approximation for graph profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HeckeLFunctions Schatten CompactlySupported Filter

attribute [local instance] InnerProductSpace.complexToReal

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

/-- Input: the image of real tensors under the weight map. -/
def TensorCriterion : Prop :=
  ∀ {n} (w : Weight n H), (∃ t, wtT H.quat t = w) ↔
    ∀ p, H.quat.Commutes (w.2 p) ∧ IsTraceClass (w.2 p)

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Approximation in a permission, in a single order interval. -/
def Approximable : Prop :=
  ∀ {U : Set (TimeGroup K)}, IsOpen U → ∀ b : CcOn U,
    ∃ d : CcOn U, 0 ≤ d ∧ ∀ ε : ℝ, 0 < ε →
      ∃ a, |b - a| ≤ ε • d ∧ IsTraceClass (graphOpR H a.val)

variable {H} {Y : Type} [TopologicalSpace Y] (d : C_c(Y, ℝ) →ₗ[ℝ] ℝ)
    (P : Permission (TimeGroup K))

lemma TensorCriterion.matching (h : H.TensorCriterion) (f : P.Dvs Y) :
    (∃ t, wtT H.quat t = wtP H d P f) ↔ ∀ p, IsTraceClass (graphOpR H (f.2 p)) := by
  rw [h]
  refine forall_congr' fun p => ?_
  rw [and_iff_right (wtP_commutes H d P f p), wtP_snd]
  refine ⟨fun h => ?_, fun h => (h.smul _).neg⟩
  simpa [smul_smul] using h.neg.smul 2

lemma TensorCriterion.matching_graph (h : H.TensorCriterion) (p) (b : CcOn (P.perm p)) :
    (∃ t, wtT H.quat t = wtP H d P (P.graph Y p b)) ↔ IsTraceClass (graphOpR H b) := by
  rw [h.matching]
  constructor
  · intro h; simpa using h p
  · intro h q
    by_cases hq : q = p
    · subst q; simpa using h
    · simp [hq]

open _root_.MeasureTheory TimeGroup

local notation "Test" => C_c(TimeGroup K, ℝ)

variable (H)

/-- Real graph operator estimate, also with any nonnegative envelope. -/
lemma graphOpR_le {a b : Test} (hab : |a| ≤ b) :
    ‖graphOpR H a‖ ≤ ∫ z, b z * Real.exp (z.1.toAdd / 2) ∂kappa K := by
  have h : 0 ≤ b := (abs_nonneg _).trans hab
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun z =>
    mul_nonneg (h z) (Real.exp_pos _).le) fun x => ?_
  rw [graphOpR_apply, ← integral_mul_const]
  have hi := integrable_graph_weight b (f := fun z => Real.exp (z.1.toAdd / 2)) (by fun_prop)
  refine norm_integral_le_of_norm_le (hi.mul_const _) <| Eventually.of_forall fun z => ?_
  rw [norm_smul, Real.norm_eq_abs, norm_pull, ← mul_assoc]
  gcongr
  exact hab z

private lemma momLim {a : ℕ → Test} {b d : Test} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (nhds 0)) (h : ∀ j, |b - a j| ≤ (r j) • d)
    {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (f : Test →ₗ[ℝ] E) (g : TimeGroup K → ℝ)
    (bound : ∀ u v, |u| ≤ v → ‖f u‖ ≤ ∫ z, v z * g z ∂kappa K) :
    Tendsto (fun j => f (a j)) atTop (nhds (f b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (g := fun j =>
    r j * ∫ z, d z * g z ∂kappa K) (fun j => ?_) ?_
  · rw [norm_sub_rev, ← map_sub]
    simpa [mul_assoc, integral_const_mul] using bound _ _ (h j)
  · simpa only [zero_mul] using hr.mul_const _

lemma graphMoments_lim {a : ℕ → Test} {b d : Test} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (nhds 0)) (h : ∀ j, |b - a j| ≤ (r j) • d) :
    Tendsto (fun j => graphMu (a j)) atTop (nhds (graphMu b)) ∧
    Tendsto (fun j => graphNu (a j)) atTop (nhds (graphNu b)) ∧
    Tendsto (fun j => graphOpR H (a j)) atTop (nhds (graphOpR H b)) := by
  refine ⟨momLim hr h _ (fun _ => 1) ?_, momLim hr h _ scale ?_,
    momLim hr h _ _ (fun _ _ => graphOpR_le H)⟩
  · intro u v huv
    rw [graphMu_apply]
    refine norm_integral_le_of_norm_le (integrable_graph_weight v continuous_const)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, mul_one]; exact huv z
  · intro u v huv
    rw [graphNu_apply]
    refine norm_integral_le_of_norm_le (integrable_graph_weight v (by fun_prop))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, RCLike.ofReal_real_eq_id, id_eq, abs_of_pos (scale_pos _)]
    exact mul_le_mul_of_nonneg_right (huv z) (scale_pos _).le

lemma wtP_lim {a : ℕ → P.Dvs Y} {b c : P.Dvs Y} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (nhds 0)) (h : ∀ j, |b - a j| ≤ (r j) • c)
    (hu : ∀ j, (a j).1 = b.1) :
    Tendsto (fun j => wtP H d P (a j)) atTop (nhds (wtP H d P b)) := by
  have m (p) := graphMoments_lim H hr (a := fun j => (a j).2 p)
    (b := b.2 p) (d := c.2 p) (fun j => (h j).2 p)
  refine Tendsto.prodMk_nhds (x := (wtP H d P b).1) (y := (wtP H d P b).2)
    (mx := fun j => (wtP H d P (a j)).1)
    (my := fun j => (wtP H d P (a j)).2) ?_ ?_
  · apply tendsto_pi_nhds.2
    intro i
    simp only [wtP_fst,hu]
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun p _ => Tendsto.add ?_ ?_)
    · by_cases e : i = p.i
      · simpa [e] using (m p).1
      · simp only [ite_eq_right e]; exact tendsto_const_nhds
    · by_cases e : i = p.j
      · simpa [e] using (m p).2.1
      · simp only [ite_eq_right e]; exact tendsto_const_nhds
  · apply tendsto_pi_nhds.2
    intro p
    simp only [wtP_snd]
    exact ((m p).2.2.const_smul _).neg

variable {H}

/-- Simultaneous approximation for a given profile; tensor representatives of the
approximants, convergence of their weights. Use finite linear combinations to obtain
a linear family (if needed). -/
lemma TensorCriterion.approx (h : H.TensorCriterion) (ha : H.Approximable)
    (b : P.Dvs Y) :
    ∃ (c : P.Dvs Y) (a : ℕ → P.Dvs Y) (t : ℕ → Tens P.n H), 0 ≤ c ∧
      (∀ j, |b - a j| ≤ (j+1 : ℝ)⁻¹ • c) ∧
      (∀ j, wtT H.quat (t j) = wtP H d P (a j)) ∧
      Tendsto (fun j => wtP H d P (a j)) atTop (nhds (wtP H d P b)) := by
  choose c hc hca using fun p => ha (P.isOpen p) (b.2 p)
  choose a ha ht using fun (j : ℕ) p => hca p ((j:ℝ)+1)⁻¹ (by positivity)
  choose t htt using fun j => (h.matching d P (b.1,a j)).mpr (ht j)
  have hh (j : ℕ) : |b - (b.1,a j)| ≤ (j+1 : ℝ)⁻¹ • ((0,c) : P.Dvs Y) := by
    constructor
    · change |b.1 - b.1| ≤ _ • 0
      simp
    · exact ha j
  have hlim : Tendsto (fun j : ℕ => (j+1 : ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨(0,c), _, _, ⟨le_rfl,hc⟩, hh, htt, wtP_lim H d P hlim hh (fun _ => rfl)⟩

end OAI.NumberTheory.Langlands.Harmonic
