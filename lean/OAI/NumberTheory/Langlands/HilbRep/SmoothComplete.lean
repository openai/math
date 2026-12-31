module

public import Mathlib.Algebra.Lie.OfAssociative
public import OAI.NumberTheory.Langlands.HilbRep.SemiTopology
import OAI.LieTheory.Langlands.Family
import OAI.NumberTheory.Langlands.Continuity
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Completeness of smooth vectors

We show the jet-table embedding has closed image. Given limiting vectors indexed
by words in Lie algebra elements, we have to show their orbit derivatives agree
along each edge of the tree. A mean-value estimate survives closure and gives the
derivative; then smoothness follows from `smooth_of_family`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open LieTheory.Langlands

open LieAlg Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  (π : HilbRep G)

lemma hasDerivAt_exp_smul_of_zero (X : LieAlg G) {v w : π}
    (hd : HasDerivAt (fun t : ℝ => π.ρ (exp (t • X)) v) w 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ => π.ρ (exp (t • X)) v) (π.ρ (exp (s • X)) w) s := by
  have h := ((π.ρ (exp (s • X))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    zero_add, zero_smul, exp_zero, ρ_one, exp_add_smul, ρ_mul] using h

lemma hasDerivAt_exp_smul (X : LieAlg G) (v : π.Smooth) (s : ℝ) :
    HasDerivAt (fun t : ℝ => π.ρ (exp (t • X)) v)
      (π.ρ (exp (s • X)) (π.dρ X v)) s :=
  π.hasDerivAt_exp_smul_of_zero X (π.hasDerivAt_dρ X v) s

private def Estimate (X : LieAlg G) (a b : π) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1,
    ‖π.ρ (exp X) a - a - b‖ ≤ ‖π.ρ (exp (t • X)) b - b‖

private lemma estimate_of_deriv (X : LieAlg G) {v b : π}
    (hd : HasDerivAt (fun t : ℝ => π.ρ (exp (t • X)) v) b 0) :
    Estimate π X v b := by
  let f := fun t : ℝ => π.ρ (exp (t • X)) v - t • b
  let f' := fun t : ℝ => π.ρ (exp (t • X)) b - b
  have hf (t) : HasDerivAt f (f' t) t :=
    (π.hasDerivAt_exp_smul_of_zero X hd t).sub (by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const b)
  have hc : Continuous f' :=
    ((π.continuous_ρ b).comp
      (continuous_exp.comp (continuous_id.smul continuous_const))).sub continuous_const
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hc.norm.continuousOn
  refine ⟨t, ht, ?_⟩
  rw [sub_right_comm]
  simpa only [f, one_smul, zero_smul, exp_zero, ρ_one, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' (fun x _ => (hf x).hasDerivWithinAt)
      (fun _ hx => hm ⟨hx.1, hx.2.le⟩)

private lemma closed_estimate {T : Type*} [TopologicalSpace T] {a b : T → π}
    (ha : Continuous a) (hb : Continuous b) (X : LieAlg G) :
    IsClosed {t | Estimate π X (a t) (b t)} := by
  let S : Set (T × Set.Icc (0 : ℝ) 1) :=
    {p | ‖π.ρ (exp X) (a p.1) - a p.1 - b p.1‖ ≤
      ‖π.ρ (exp ((p.2 : ℝ) • X)) (b p.1) - b p.1‖}
  have eq : {t | Estimate π X (a t) (b t)} = Prod.fst '' S := by
    ext t
    constructor
    · rintro ⟨u, hu, h⟩
      exact ⟨(t, ⟨u, hu⟩), h, rfl⟩
    · rintro ⟨⟨_, u⟩, h, rfl⟩
      exact ⟨u.val, u.property, h⟩
  rw [eq]
  apply isClosedMap_fst_of_compactSpace
  refine isClosed_le (((((π.ρ _).continuous.comp ha).sub ha).sub hb).comp
    continuous_fst).norm ?_
  refine ((π.continuous_ρ_apply ?_ (hb.comp continuous_fst)).sub
    (hb.comp continuous_fst)).norm
  exact continuous_exp.comp ((continuous_subtype_val.comp continuous_snd).smul continuous_const)

private lemma hasFDerivAt_estimate (a : π) (L : LieAlg G →L[ℝ] π)
    (h : ∀ X, Estimate π X a (L X)) :
    HasFDerivAt (fun X => π.ρ (exp X) a) L 0 := by
  let D := fun Y => ((π.ρ (exp Y)).restrictScalars ℝ).comp L - L
  have hD : Continuous D := continuous_clm_apply.mpr fun X =>
    ((π.continuous_ρ (L X)).comp continuous_exp).sub continuous_const
  have hz : D 0 = 0 := by
    ext X
    change π.ρ (exp 0) (L X) - L X = 0
    rw [exp_zero, ρ_one, sub_self]
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  simp only [exp_zero, ρ_one, sub_zero]
  intro c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp
    ((hD.norm.tendsto 0).eventually (gt_mem_nhds (by rwa [hz, norm_zero])))
  filter_upwards [Metric.ball_mem_nhds (0 : LieAlg G) hδ] with X hX
  obtain ⟨t, ht, he⟩ := h X
  have htX : t • X ∈ Metric.ball (0 : LieAlg G) δ := by
    rw [Metric.mem_ball, dist_zero_right] at *
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hX
  have bound : ‖D (t • X)‖ < c := hd htX
  exact he.trans (((D _).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right bound.le (norm_nonneg _)))

private lemma jet_of_estimate (a : List (LieAlg G) → π)
    (ha : ∀ xs X Y, a ((X + Y) :: xs) = a (X :: xs) + a (Y :: xs))
    (hs : ∀ xs (c : ℝ) X, a ((c • X) :: xs) = c • a (X :: xs))
    (he : ∀ xs X, Estimate π X (a xs) (a (X :: xs))) :
    ∃ v : π.Smooth, ∀ xs, (π.dρs xs v : π) = a xs := by
  have h (xs) (g) :
      ∃ L : LieAlg G →L[ℝ] π, HasFDerivAt (fun X => π.ρ (g * exp X) (a xs)) L 0 ∧
        ∀ X, L X = π.ρ g (a (X :: xs)) := by
    let L := (LinearMap.mk (AddHom.mk (fun X => a (X :: xs)) (ha xs)) (hs xs) :
      LieAlg G →ₗ[ℝ] π).toContinuousLinearMap
    simp only [ρ_mul]
    exact ⟨_, ((π.ρ g).restrictScalars ℝ).hasFDerivAt.comp 0
      (hasFDerivAt_estimate π (a xs) L (he xs)), fun _ => rfl⟩
  let v : π.Smooth := ⟨a [], smooth_of_family (fun xs g => π.ρ g (a xs)) h⟩
  refine ⟨v, fun xs => ?_⟩
  induction xs with
  | nil => rfl
  | cons X xs ih =>
    obtain ⟨L, hd, hL⟩ := h xs 1
    rw [dρs_cons, val_dρ, ih, leftD, hd.fderiv, hL, ρ_one]

/-- Recognize smooth vectors using directional derivatives. -/
lemma exists_jetTable_of_tower (a : List (LieAlg G) → π)
    (ha : ∀ xs X Y, a ((X + Y) :: xs) = a (X :: xs) + a (Y :: xs))
    (hs : ∀ xs (c : ℝ) X, a ((c • X) :: xs) = c • a (X :: xs))
    (hd : ∀ xs X, HasDerivAt (fun t : ℝ => π.ρ (exp (t • X)) (a xs)) (a (X :: xs)) 0) :
    ∃ v : π.Smooth, ∀ xs, (π.dρs xs v : π) = a xs :=
  jet_of_estimate π a ha hs (fun xs X => estimate_of_deriv π X (hd xs X))

lemma isClosed_range_jetTable : IsClosed (Set.range (Smooth.jetTable π)) := by
  refine isClosed_of_closure_subset fun a ha => ?_
  -- Linearity persists, and so does the mean value estimate.
  have hadd (xs) (X Y) : a ((X + Y) :: xs) = a (X :: xs) + a (Y :: xs) := by
    refine (isClosed_eq (continuous_apply ((X + Y) :: xs))
      ((continuous_apply (X :: xs)).add (continuous_apply (Y :: xs)))).closure_subset_iff.mpr
      ?_ ha
    rintro _ ⟨v, rfl⟩
    let w := π.dρs xs v
    change (π.dρ (X + Y) w : π) = (π.dρ X w : π) + (π.dρ Y w : π)
    rw [dρ_add]
    rfl
  have hs (xs) (c : ℝ) (X) : a ((c • X) :: xs) = c • a (X :: xs) := by
    refine (isClosed_eq (continuous_apply ((c • X) :: xs))
      ((continuous_const (y := c)).smul (continuous_apply (X :: xs)))).closure_subset_iff.mpr ?_ ha
    rintro _ ⟨v, rfl⟩
    let w := π.dρs xs v
    change (π.dρ (c • X) w : π) = c • (π.dρ X w : π)
    rw [dρ_smul]
    rfl
  have he (xs X) : Estimate π X (a xs) (a (X :: xs)) := by
    refine (closed_estimate π (continuous_apply xs)
      (continuous_apply (X :: xs)) X).closure_subset_iff.mpr ?_ ha
    rintro _ ⟨v, rfl⟩
    exact estimate_of_deriv π X (π.hasDerivAt_dρ X (π.dρs xs v))
  obtain ⟨v, hv⟩ := jet_of_estimate π a hadd hs he
  exact ⟨v, funext hv⟩

instance : CompleteSpace π.Smooth :=
  (Smooth.isUniformEmbedding_jetTable π).isUniformInducing.completeSpace
    (π.isClosed_range_jetTable.isComplete)

open scoped Uniformity in
instance : (𝓤 π.Smooth).IsCountablyGenerated :=
  IsUniformAddGroup.uniformity_countably_generated

/-!
## Difference quotients converge in the smooth topology

To establish convergence we commute past derived actions. The commutator terms
already converge by continuity. This also gives the Lie bracket formula.
-/

private def q (X : LieAlg G) (v : π.Smooth) (t : ℝ) : π.Smooth :=
  t⁻¹ • (π.sρ (exp (t • X)) v - v)

private lemma tendsto_val_q (X : LieAlg G) (v : π.Smooth) :
    Tendsto (fun t => π.sVal (q π X v t)) (𝓝[≠] 0) (𝓝 (π.sVal (π.dρ X v))) := by
  simpa only [sVal_apply, q, Smooth.val_real_smul, Smooth.val_sub, val_sρ,
    zero_add, zero_smul, exp_zero, ρ_one] using
    (hasDerivAt_iff_tendsto_slope_zero.mp (π.hasDerivAt_dρ X v))

lemma dρ_sub (X Y : LieAlg G) : π.dρ (X - Y) = π.dρ X - π.dρ Y := map_sub π.dρLinear _ _

private lemma tendsto_graph_eval {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (F : ℝ → A → B) (hF : Continuous (fun p : ℝ × A => F p.1 p.2))
    {Z : ℝ → A} {a : A} (h : Tendsto Z (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun t => F t (Z t)) (𝓝[≠] 0) (𝓝 (F 0 a)) :=
  (hF.tendsto (0, a)).comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h)

private lemma tendsto_comm (X Y : LieAlg G) (v : π.Smooth) :
    Tendsto (fun t => q π X (π.dρ Y v) t - π.dρ Y (q π X v t))
      (𝓝[≠] 0) (𝓝 (π.dρ ⁅X,Y⁆ v)) := by
  let g := fun t : ℝ => exp (t • X)
  let Z := fun t : ℝ => t⁻¹ • (Y - Ad (g t)⁻¹ Y)
  have hZ : Tendsto Z (𝓝[≠] 0) (𝓝 ⁅X,Y⁆) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_Ad_exp (-X) Y)).neg
    simp only [zero_add, zero_smul, exp_zero, inv_one, Ad_one, smul_neg, exp_neg] at h
    simpa only [← smul_neg, neg_sub, neg_lie, neg_neg] using h
  have hc : Continuous (fun p : ℝ × LieAlg G => π.sρ (g p.1) (π.dρ p.2 v)) :=
    π.continuous_sρ_apply (continuous_exp.comp (continuous_fst.smul continuous_const))
      ((π.continuous_dρ v).comp continuous_snd)
  have he (t : ℝ) :
      q π X (π.dρ Y v) t - π.dρ Y (q π X v t) = π.sρ (g t) (π.dρ (Z t) v) := by
    unfold q Z g
    rw [ContinuousLinearMap.map_smul_of_tower, map_sub, dρ_sρ, ← smul_sub,
      sub_sub_sub_cancel_right, ← map_sub, ← ContinuousLinearMap.map_smul_of_tower]
    rw [dρ_smul, dρ_sub]
    rfl
  simp_rw [he]
  have hz : π.sρ (g 0) (π.dρ ⁅X,Y⁆ v) = π.dρ ⁅X,Y⁆ v := by
    simp only [g, zero_smul, exp_zero, map_one]
    rfl
  rw [← hz]
  exact tendsto_graph_eval (fun t W => π.sρ (g t) (π.dρ W v)) hc hZ

private lemma q_converges (X : LieAlg G) (xs : List (LieAlg G)) (v : π.Smooth) :
    ∃ a, Tendsto (fun t => π.sVal (π.dρs xs (q π X v t))) (𝓝[≠] 0) (𝓝 a) := by
  induction xs using List.reverseRecOn generalizing v with
  | nil => exact ⟨_, tendsto_val_q π X v⟩
  | append_singleton xs Y ih =>
    obtain ⟨a, ha⟩ := ih (π.dρ Y v)
    let L := π.sVal.comp (π.dρs xs)
    have h := ha.sub ((L.continuous.tendsto _).comp (tendsto_comm π X Y v))
    refine ⟨_, Tendsto.congr' (Eventually.of_forall fun t => ?_) h⟩
    simp only [dρs_append, Function.comp_apply, map_sub]
    exact sub_sub_cancel (L _) (L _)

lemma tendsto_dρ (X : LieAlg G) (v : π.Smooth) :
    Tendsto (fun t : ℝ => t⁻¹ • (π.sρ (exp (t • X)) v - v))
      (𝓝[≠] 0) (𝓝 (π.dρ X v)) := by
  choose a ha using fun xs => q_converges π X xs v
  have h : Tendsto (Smooth.jetTable π ∘ q π X v) (𝓝[≠] 0) (𝓝 a) :=
    tendsto_pi_nhds.mpr ha
  obtain ⟨w, hw⟩ := π.isClosed_range_jetTable.mem_of_tendsto h
    (Eventually.of_forall fun _ => ⟨_, rfl⟩)
  have e : w = π.dρ X v :=
    Smooth.ext ((congrFun hw []).trans (tendsto_nhds_unique (ha []) (tendsto_val_q π X v)))
  rw [← e]
  apply (Smooth.isUniformEmbedding_jetTable π).isEmbedding.isInducing.tendsto_nhds_iff.mpr
  rw [hw]
  exact h

lemma dρ_lie_apply (X Y : LieAlg G) (v : π.Smooth) :
    π.dρ ⁅X,Y⁆ v = π.dρ X (π.dρ Y v) - π.dρ Y (π.dρ X v) :=
  tendsto_nhds_unique (tendsto_comm π X Y v)
    ((π.tendsto_dρ X _).sub (((π.dρ Y).continuous.tendsto _).comp (π.tendsto_dρ X v)))

lemma dρ_lie (X Y : LieAlg G) :
    π.dρ ⁅X,Y⁆ = ⁅π.dρ X, π.dρ Y⁆ := by
  rw [Ring.lie_def]
  exact ContinuousLinearMap.ext (π.dρ_lie_apply X Y)

attribute [local instance 100] LieRing.ofAssociativeRing

@[expose] def dρLie : LieAlg G →ₗ⁅ℝ⁆ (π.Smooth →L[ℂ] π.Smooth) where
  toLinearMap := π.dρLinear
  map_lie' := π.dρ_lie _ _

@[simp] lemma dρLie_apply (X : LieAlg G) : π.dρLie X = π.dρ X := rfl

end OAI.NumberTheory.Langlands.HilbRep
