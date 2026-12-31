module

public import OAI.NumberTheory.Langlands.Degree.DegreeReg
public import OAI.NumberTheory.Langlands.Profile.Edge

/-!
# Integrating inequalities by local increments
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet
open Filter Topology _root_.MeasureTheory

theorem integrable_antitone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) {g : α → ℝ} (hf : ∀ n, Integrable (f n) μ) (ha : Antitone f)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (b : ℝ) (hb : ∀ n, b ≤ ∫ x, f n x ∂μ) : Integrable g μ := by
  suffices a : Integrable (f 0 - g) μ by simpa using (hf 0).sub a
  have h0 : 0 ≤ᵐ[μ] f 0 - g := Eventually.of_forall fun x =>
    sub_nonneg.mpr (le_of_tendsto' (h x) fun n => ha (Nat.zero_le n) x)
  refine ⟨(hf 0).1.sub (aestronglyMeasurable_of_tendsto_ae _ (fun n => (hf n).1)
    (Eventually.of_forall h)), (hasFiniteIntegral_iff_ofReal h0).mpr ?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := (∫ x, f 0 x ∂μ) - b))
  apply le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (fun n => ((hf 0).sub (hf n)).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun x _ _ h => ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl (ha h x)))
    (Eventually.of_forall fun x => ENNReal.tendsto_ofReal (tendsto_const_nhds.sub (h x))))
  intro n
  rw [← ofReal_integral_eq_lintegral_ofReal ((hf 0).sub (hf n))
    (Eventually.of_forall fun x => sub_nonneg.mpr (ha zero_le x)), integral_sub' (hf 0) (hf n)]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl (hb n))

open Profile TimeGroup
variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G] [IsTopologicalGroup G]
  [CompactSpace G] [BorelSpace G]

variable {D : Profile G → Prop} {g : TimeGroup G → ℝ} {a b : Profile G}

theorem integrable_mul (hg : Continuous g) (a : Profile G) :
    Integrable (fun x => a x * g x) (kappa G) := by
  obtain ⟨C, hC⟩ := a.hasCompactSupport.exists_bound_of_continuousOn hg.continuousOn
  refine (a.integrable.mul_const C).mono' (a.integrable.1.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_apply]
  by_cases h : a x = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hC x (subset_tsupport _ h)) (a.nonneg x)

/-- Integrate an upper estimate against profile increments with continuous density. -/
theorem le_integral (hs : Splits D) (f : Profile G → Profile G → ℝ)
    (add : ∀ ⦃a b c⦄, D a → D b → D c → a ≤ b → b ≤ c → f a c ≤ f a b + f b c)
    (hg : Continuous g)
    (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in edge D z,
      f i.1 i.2 ≤ (i.2 - i.1).mass * (g z + ε))
    (ha : D a) (hb : D b) (hab : a ≤ b) :
    f a b ≤ ∫ x, (b - a) x * g x ∂kappa G := by
  let F ε (a b : Profile G) := ∫ x, (b - a) x * (g x + ε) ∂kappa G
  suffices main : ∀ ε, 0 < ε → f a b ≤ F ε a b by
    have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h0 := (tendsto_const_nhds (x := ∫ x, (b - a) x * g x ∂kappa G)).add
      (ht.const_mul (b - a).mass)
    rw [mul_zero, add_zero] at h0
    refine ge_of_tendsto h0 (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    simpa only [F, mass, mul_add, integral_add (integrable_mul hg _) ((b-a).integrable.mul_const _),
      integral_mul_const] using main ε hε
  intro ε hε
  have hc := hg.add_const ε
  refine hs.induction_edge (fun a b => f a b ≤ F ε a b) ?_ ?_ ha hb hab
  · intro a b c ha hb hc' hab hbc g₁ g₂
    refine (add ha hb hc' hab hbc).trans ((add_le_add g₁ g₂).trans_eq ?_)
    unfold F
    rw [← integral_add (integrable_mul hc _) (integrable_mul hc _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← add_mul, Profile.sub_apply, Profile.sub_apply, Profile.sub_apply,
      max_eq_left (sub_nonneg.mpr (hab x)), max_eq_left (sub_nonneg.mpr (hbc x)),
      max_eq_left (sub_nonneg.mpr ((hab.trans hbc) x))]
    ring
  · intro z
    filter_upwards [h z _ (half_pos hε), edge_support D
      ((hg.tendsto z).eventually (lt_mem_nhds (show g z - ε / 2 < g z by linarith)))]
      with i hi hu
    apply hi.trans
    rw [mass, ← integral_mul_const]
    refine integral_mono ((i.2 - i.1).integrable.mul_const _) (integrable_mul hc _) fun x => ?_
    by_cases hx : (i.2 - i.1) x = 0
    · simp [hx]
    · have : g z - ε / 2 < g x := hu hx
      exact mul_le_mul_of_nonneg_left (by linarith) ((i.2 - i.1).nonneg x)

/-- Remove regularization. A common finite lower bound implies integrability of
the (actual, pointwise finite) degree against the profile. -/
theorem integral_degree {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    [MetricSpace L] [RankMetric L] (D : Degree L)
    {y : TimeGroup G → L} (hy : Continuous y) (hg : ∀ z, D (y z) = ↑(g z))
    (a : Profile G) (b : ℝ)
    (h : ∀ t : ℝ, 0 < t → b ≤ ∫ z, a z * D.reg t (y z) ∂kappa G) :
    Integrable (fun z => a z * g z) (kappa G) ∧ b ≤ ∫ z, a z * g z ∂kappa G := by
  let f (n : ℕ) z := a z * D.reg (n + 1) (y z)
  have hf (n) : Integrable (f n) (kappa G) :=
    integrable_mul ((D.lipschitz_reg (by positivity)).continuous.comp hy) a
  have ha : Antitone f := fun i j hij z =>
    mul_le_mul_of_nonneg_left (D.reg_anti (by positivity)
      (add_le_add (Nat.cast_le.mpr hij) le_rfl) _) (a.nonneg z)
  have hl z : Tendsto (fun n => f n z) atTop (𝓝 (a z * g z)) := by
    apply tendsto_const_nhds.mul
    apply EReal.tendsto_coe.mp
    rw [← hg]
    exact (D.tendsto_reg _).comp
      (tendsto_atTop_mono (fun n => le_add_of_nonneg_right one_pos.le) tendsto_natCast_atTop_atTop)
  have hb (n) : b ≤ ∫ z, f n z ∂kappa G := h (n + 1) (by positivity)
  have hi := integrable_antitone f hf ha hl b hb
  exact ⟨hi, ge_of_tendsto' (integral_tendsto_of_tendsto_of_antitone hf hi
    (Eventually.of_forall fun z _ _ h => ha h z) (Eventually.of_forall hl)) hb⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
