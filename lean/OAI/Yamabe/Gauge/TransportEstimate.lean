module

public import OAI.Yamabe.Gauge.ActionDifferential
public import OAI.Analysis.Hilbert.Hilbertizable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

namespace OAI

/-!
# Homogeneous bootstrap criterion

A compactness lemma for families of solutions `u` to first-order equations whose
coefficients depend affinely on parameters `p`. Input: when `u` and its right hand
side are controlled in a low norm, `u` can be lifted continuously in a higher norm.
Concretely we require the scaled solutions' graph admits a continuous lift as specified
in `Estimate.recover`. Suppose also that a separating supply of seminorms is uniformly
bounded on solutions (in our application, solutions come from a compact group's
representation, so are pointwise bounded).

Then bounded parameters imply bounded solutions in high norm; and converging parameters
give subconvergence of solutions in high norm.
-/

open Set Filter Topology

namespace Yamabe.Gauge.Proper

variable {P H L : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

@[expose]
public def cone (sol : P → H → Prop) (i : H →L[ℝ] L) : Set (ℝ × P × L) :=
  {z | ∃ (p : P) (u : H) (r a : ℝ), sol p u ∧ z = (r, r • p, a • i u)}

public structure Estimate (sol : P → H → Prop) (i : H →L[ℝ] L) : Prop where
  compact : IsCompactOperator i
  detect : ∀ v : L, v ≠ 0 →
    ∃ (g : L → ℝ) (C : ℝ), Continuous g ∧ 0 < g v ∧
      (∀ (a : ℝ), 0 ≤ a → ∀ w, g (a • w) = a * g w) ∧
      (∀ p u, sol p u → g (i u) ≤ C)
  recover : ∃ f : ℝ × P × L → H, ContinuousOn f (closure (cone sol i)) ∧
    ∀ p u (r a : ℝ), sol p u → f (r, r • p, a • i u) = r • a • u

namespace Estimate

variable {sol : P → H → Prop} {i : H →L[ℝ] L}

private theorem small_normalized (h : Estimate sol i)
    (p : ℕ → P) (u : ℕ → H)
    (hu : ∀ n, sol (p n) (u n))
    (hl : ∀ n : ℕ, (n : ℝ) < ‖u n‖) :
    ∀ ε > 0, ∃ n, ‖‖u n‖⁻¹ • i (u n)‖ < ε := by
  have hp (n : ℕ) : 0 < ‖u n‖ := (Nat.cast_nonneg n).trans_lt (hl n)
  let a : ℕ → ℝ := fun n => ‖u n‖⁻¹
  have ha (n : ℕ) : 0 ≤ a n := inv_nonneg.mpr (hp n).le
  have ht : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun n => (hl n).le) tendsto_natCast_atTop_atTop)
  obtain ⟨K, hK, hKi⟩ :=
    (show IsCompactOperator i.toLinearMap from h.compact).image_closedBall_subset_compact 1
  have hx (n : ℕ) : a n • i (u n) ∈ K := by
    apply hKi
    refine ⟨a n • u n, ?_, map_smul i _ _⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ha n)]
    exact (inv_mul_cancel₀ (hp n).ne').le
  obtain ⟨v, -, φ, hφ, hv⟩ := hK.tendsto_subseq hx
  have : v = 0 := by
    by_contra hv0
    obtain ⟨g, C, hg, hgpos, hgsmul, hgb⟩ := h.detect v hv0
    apply not_le.mpr hgpos
    rw [← zero_mul C]
    refine le_of_tendsto_of_tendsto' ((hg.tendsto v).comp hv)
      ((ht.comp hφ.tendsto_atTop).mul_const C) ?_
    intro n
    change g (a (φ n) • _) ≤ _
    rw [hgsmul _ (ha _)]
    exact mul_le_mul_of_nonneg_left (hgb _ _ (hu _)) (ha _)
  subst v
  intro ε hε
  obtain ⟨n, hn⟩ := (hv.eventually (Metric.ball_mem_nhds 0 hε)).exists
  exact ⟨φ n, mem_ball_zero_iff.mp hn⟩

private theorem mem {p : P} {u : H} (hu : sol p u) (r a : ℝ) :
    (r, r • p, a • i u) ∈ closure (cone sol i) :=
  subset_closure ⟨p, u, r, a, hu, rfl⟩

private theorem bounded (h : Estimate sol i) (R : ℝ) :
    ∃ C : ℝ, ∀ p u, sol p u → ‖p‖ ≤ R → ‖u‖ ≤ C := by
  by_contra! bad
  choose p u hu hp hl using (fun n : ℕ => bad (n : ℝ))
  obtain ⟨f, hfc, hf⟩ := h.recover
  have hz : (0 : ℝ × P × L) ∈ closure (cone sol i) := by
    simpa using! mem (i := i) (hu 0) 0 0
  have hfz : f 0 = 0 := by simpa using! hf _ _ 0 0 (hu 0)
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.mp (hfc 0 hz) 1 one_pos
  simp only [dist_zero_right, hfz] at hδf
  obtain ⟨r, hr, hrd, hrd'⟩ : ∃ r : ℝ, 0 < r ∧ r < δ ∧ r * R < δ := by
    have h₁ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h₂ := h₁.mul_const R
    rw [zero_mul] at h₂
    exact (eventually_mem_nhdsWithin.and
      ((h₁.eventually (gt_mem_nhds hδ)).and (h₂.eventually (gt_mem_nhds hδ)))).exists
  obtain ⟨n, hn⟩ := h.small_normalized p u hu hl _ (mul_pos hr hδ)
  let a : ℝ := r⁻¹ * ‖u n‖⁻¹
  have hnear : ‖(r, r • p n, a • i (u n))‖ < δ := by
    rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
    dsimp only
    rw [norm_smul r, Real.norm_of_nonneg hr.le]
    refine ⟨hrd, (mul_le_mul_of_nonneg_left (hp n) hr.le).trans_lt hrd', ?_⟩
    rw [show a = r⁻¹ * ‖u n‖⁻¹ from rfl, mul_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]
    exact hn
  have hsmall := hδf (mem (hu n) r a) hnear
  rw [hf _ _ r a (hu n)] at hsmall
  have hpos := (Nat.cast_nonneg n).trans_lt (hl n)
  dsimp only [a] at hsmall
  rw [mul_smul, smul_smul r, mul_inv_cancel₀ hr.ne', one_smul,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne'] at hsmall
  exact (lt_irrefl _) hsmall

public theorem tight (h : Estimate sol i) (R : ℝ) :
    ∃ K : Set L, IsCompact K ∧ ∀ p u, sol p u → ‖p‖ ≤ R → i u ∈ K := by
  obtain ⟨C, hC⟩ := h.bounded R
  obtain ⟨K, hK, hKi⟩ :=
    (show IsCompactOperator i.toLinearMap from h.compact).image_closedBall_subset_compact C
  exact ⟨K, hK, fun p u hu hp =>
    hKi ⟨u, mem_closedBall_zero_iff.mpr (hC p u hu hp), rfl⟩⟩

public theorem subseq (h : Estimate sol i) (p : ℕ → P) (u : ℕ → H)
    (hu : ∀ n, sol (p n) (u n))
    {a : P} (hp : Tendsto p atTop (𝓝 a)) :
    ∃ (φ : ℕ → ℕ) (b : H), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 b) := by
  obtain ⟨R, hR⟩ := hp.norm.bddAbove_range
  obtain ⟨K, hK, hKi⟩ := h.tight R
  obtain ⟨v, -, φ, hφ, hv⟩ := hK.tendsto_subseq
    (fun n => hKi _ _ (hu n) (hR (mem_range_self _)))
  have hz : Tendsto (fun n => ((1 : ℝ), p (φ n), i (u (φ n)))) atTop (𝓝 (1, a, v)) :=
    tendsto_const_nhds.prodMk_nhds ((hp.comp hφ.tendsto_atTop).prodMk_nhds hv)
  have hm : ∀ᶠ n in atTop, (1, p (φ n), i (u (φ n))) ∈ closure (cone sol i) :=
    .of_forall fun n => by simpa using mem (i := i) (hu (φ n)) 1 1
  obtain ⟨f, hfc, hf⟩ := h.recover
  have hfz := hfc _ (isClosed_closure.mem_of_tendsto hz hm)
  refine ⟨φ, _, hφ, (hfz.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, hm⟩)).congr ?_⟩
  intro n
  simpa only [Function.comp_apply, one_smul] using hf _ _ 1 1 (hu (φ n))

end Estimate
end Yamabe.Gauge.Proper

/-! # A left parametrix criterion -/

namespace Analysis.Hilbert

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (T : E →L[ℝ] F)
  (hc : ∀ u : ℕ → E, (∀ n, ‖u n‖ ≤ 1) → Tendsto (T ∘ u) atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (x : E), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x))

include hc

private theorem kernel_fd : FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) := by
  rw [← isCompactOperator_id_iff_finiteDimensional]
  refine ⟨Metric.closedBall 0 1, ?_, Metric.closedBall_mem_nhds _ one_pos⟩
  apply IsSeqCompact.isCompact
  intro v hv
  let u : ℕ → E := fun n ↦ (v n : E)
  have hu : ∀ n, ‖u n‖ ≤ 1 := fun n ↦
    show ‖v n‖ ≤ 1 from mem_closedBall_zero_iff.mp (hv n)
  have huz : Tendsto (T ∘ u) atTop (𝓝 0) := by
    rw [show T ∘ u = fun _ ↦ 0 from funext fun n ↦ (v n).property]
    exact tendsto_const_nhds
  obtain ⟨φ, x, hφ, hx⟩ := hc u hu huz
  have hxz : T x = 0 :=
    tendsto_nhds_unique ((T.continuous.tendsto _).comp hx) (huz.comp hφ.tendsto_atTop)
  have hxn : ‖x‖ ≤ 1 := le_of_tendsto' hx.norm (fun _ ↦ hu _)
  refine ⟨⟨x, hxz⟩, mem_closedBall_zero_iff.mpr hxn, φ, hφ, ?_⟩
  exact tendsto_subtype_rng.mpr hx

private theorem antilipschitz (hinj : Function.Injective T) : ∃ K, AntilipschitzWith K T := by
  suffices h : ∃ K : NNReal, ∀ x, ‖x‖ ≤ (K : ℝ) * ‖T x‖ by
    obtain ⟨K, hK⟩ := h
    exact ⟨K, T.antilipschitz_of_bound hK⟩
  by_contra! h
  have hquasi (n : ℕ) : ∃ y : E, ‖y‖ = 1 ∧ ‖T y‖ ≤ 1 / (n + 1 : ℝ) := by
    obtain ⟨x, hx⟩ := h (n + 1)
    simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at hx
    have hn : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
      rw [inv_mul_le_iff₀ hn, mul_one_div, le_div_iff₀ (by positivity), mul_comm]
      exact hx.le
  choose u hu huz using hquasi
  have huz' : Tendsto (T ∘ u) atTop (𝓝 0) :=
    squeeze_zero_norm huz tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, x, hφ, hx⟩ := hc u (fun n ↦ (hu n).le) huz'
  have hxz : T x = 0 :=
    tendsto_nhds_unique ((T.continuous.tendsto _).comp hx) (huz'.comp hφ.tendsto_atTop)
  have hx0 : x = 0 := hinj (hxz.trans (map_zero T).symm)
  have : (1 : ℝ) ≤ ‖x‖ := ge_of_tendsto' hx.norm (fun n ↦ (hu (φ n)).ge)
  norm_num [hx0] at this

variable [CompleteSpace E] [CompleteSpace F] [Hilbertizable F]

private theorem has_left_inverse (hinj : Function.Injective T) : T.HasLeftInverse := by
  obtain ⟨K, hK⟩ := antilipschitz T hc hinj
  have hc' := hK.isClosed_range T.uniformContinuous
  exact .of_injective_of_isClosed_range_of_closedComplement_range hinj hc'
    (Hilbertizable.closedComplemented _ hc')

/-- A left parametrix exists for a map to a Hilbertizable Banach space provided
every bounded sequence mapped to a null sequence has a convergent subsequence. -/
private theorem left_parametrix :
    ∃ B : F →L[ℝ] E, IsCompactOperator (B ∘L T - ContinuousLinearMap.id ℝ E : E →L[ℝ] E) := by
  let W := LinearMap.ker T.toLinearMap
  have hfd : FiniteDimensional ℝ W := kernel_fd T hc
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional W
  let T' := T.prod P
  have hT' : T'.HasLeftInverse := by
    apply has_left_inverse
    · intro u hu huz
      exact hc u hu ((continuous_fst.tendsto _).comp huz)
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hxW : x ∈ W := congrArg Prod.fst hx
      have hxP : P x = 0 := congrArg Prod.snd hx
      exact congrArg Subtype.val ((hP ⟨x, hxW⟩).symm.trans hxP)
  obtain ⟨B', hB'⟩ := hT'
  let B := B' ∘L ContinuousLinearMap.inl ℝ F W
  let C := B' ∘L ContinuousLinearMap.inr ℝ F W
  have : B ∘L T - ContinuousLinearMap.id ℝ E = (-C) ∘L P := by
    ext x
    change B' (T x, 0) - x = -B' (0, P x)
    rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← map_add]
    simpa [T'] using hB' x
  refine ⟨B, ?_⟩
  rw [this]
  have hW : IsCompactOperator (id : W → W) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr hfd
  exact (hW.comp_clm P).clm_comp (-C)

end Analysis.Hilbert

namespace Yamabe.Gauge.Proper

open Filter Topology Analysis.Hilbert

/-- Left parametrix for the velocity of a proper orbit with a local exponential.
Used for smooth affine actions; `origin` is the orbit through zero. -/
private theorem velocity_split
    {G : Type*} [TopologicalSpace G] [RegularSpace G]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Hilbertizable F]
    (T : E →L[ℝ] F)
    (origin : G → F)
    (proper : ∀ u : ℕ → G, Tendsto (origin ∘ u) atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (g : G), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 g))
    (lin : G → (F →L[ℝ] F)) (hlin : Continuous lin)
    (exp : E → G) (log : G → E)
    (hexp : ContinuousAt exp 0)
    (hlog : ∀ᶠ g in 𝓝 (exp 0), ContinuousAt log g)
    (hinv : ∀ᶠ ξ in 𝓝 0, log (exp ξ) = ξ)
    (hzero : origin (exp 0) = 0)
    (hder : ∀ ξ (t : ℝ),
      HasDerivAt (fun s : ℝ => origin (exp (s • ξ))) (lin (exp (t • ξ)) (T ξ)) t) :
    ∃ B : F →L[ℝ] E,
      IsCompactOperator (B ∘L T - ContinuousLinearMap.id ℝ E : E →L[ℝ] E) := by
  apply left_parametrix
  obtain ⟨s, hs, hsc, hslog⟩ := exists_mem_nhds_isClosed_subset hlog
  obtain ⟨C, hC⟩ := exists_gt ‖lin (exp 0)‖
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > (0 : ℝ), ∀ ξ : E, ‖ξ‖ ≤ δ →
      log (exp ξ) = ξ ∧ exp ξ ∈ s ∧ ‖lin (exp ξ)‖ < C := by
    simpa only [mem_closedBall_zero_iff] using Metric.nhds_basis_closedBall.eventually_iff.mp
      (hinv.and (hexp.eventually ((show ∀ᶠ g in 𝓝 (exp 0), g ∈ s from hs).and
        ((hlin.norm.tendsto _).eventually (gt_mem_nhds hC)))))
  intro u hu ht
  have hsmall (n : ℕ) (t : ℝ) (h : t ∈ Set.Icc 0 δ) : ‖t • u n‖ ≤ δ := by
    rw [norm_smul, Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_right h.1 (hu n)).trans h.2
  let v : ℕ → G := fun n => exp (δ • u n)
  have hv : Tendsto (origin ∘ v) atTop (𝓝 0) := by
    have hb := ((ht.norm.const_mul C).mul_const ‖δ‖)
    rw [norm_zero, mul_zero, zero_mul] at hb
    refine squeeze_zero_norm ?_ hb
    intro n
    have hd (t : ℝ) (h : t ∈ Set.Icc 0 δ) :
        ‖lin (exp (t • u n)) (T (u n))‖ ≤ C * ‖T (u n)‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hδ' _ (hsmall n t h)).2.2.le (norm_nonneg _))
    simpa only [zero_smul, hzero, sub_zero] using!
      (convex_Icc (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ => (hder (u n) t).hasDerivWithinAt) hd
        (Set.left_mem_Icc.mpr hδ.le) (Set.right_mem_Icc.mpr hδ.le)
  have hv' (n : ℕ) := hδ' _ (hsmall n δ ⟨hδ.le, le_rfl⟩)
  obtain ⟨φ, g, hφ, hg⟩ := proper v hv
  have hgs := hsc.mem_of_tendsto hg (.of_forall fun n => (hv' _).2.1)
  have hc : ContinuousAt log g := hslog hgs
  refine ⟨φ, δ⁻¹ • log g, hφ, ((hc.tendsto.comp hg).const_smul _).congr ?_⟩
  intro n
  change δ⁻¹ • log (exp _) = _
  rw [(hv' _).1, inv_smul_smul₀ hδ.ne']
  rfl

end Yamabe.Gauge.Proper

/-! ## Affine gauge action -/

namespace Yamabe.Gauge.Proper

open Manifolds Analysis.Hilbert

variable {G G' : Type*}
  [Group G] [TopologicalSpace G] [Space G]
  [Group G'] [TopologicalSpace G'] [Space G']
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem act_split [LieGroup G] [RegularSpace G]
    [CompleteSpace E] [Hilbertizable E]
    (a : AffineAction G E) (h : a.SequentiallyProper) :
    ∃ B : E →L[ℝ] Lie G,
      IsCompactOperator (B ∘L a.velocity 0 - ContinuousLinearMap.id ℝ (Lie G)) := by
  have hz : Lie.exp G 0 = 1 := by
    simpa using (Lie.exp_add_smul G 0 0 0).symm
  refine velocity_split _ (fun g => a.act g 0) ?_
    _ a.smooth_lin.continuous _ (Lie.log G) (Lie.smooth_exp G).continuous.continuousAt ?_
    (Lie.log_exp_ee G) (by rw [hz, a.one_act]) (a.hasDerivAt_exp_smul' 0)
  · exact fun _ ht => h tendsto_const_nhds ht
  · rw [hz]
    exact (Lie.smoothAt_log G).eventually.mono fun _ hx => hx.continuousAt

@[expose] public def transport (a : AffineAction G E) {H : Type*} (e : G → H) (p : E × E) (u : H) : Prop :=
  ∃ g, a.act g p.1 = p.2 ∧ e g = u

public theorem Estimate.good [LieGroup G] [CompleteSpace E] [Hilbertizable E]
    {a : AffineAction G E} {H L : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : G → H} {i : H →L[ℝ] L}
    (h : Estimate (transport a e) i)
    (he : IsClosedEmbedding e)
    {e' : G' → L} (he' : IsClosedEmbedding e')
    (r : SmoothRepresentation G' E)
    (hr : ∀ g : G, ∃ g' : G', i (e g) = e' g' ∧ a.lin g = r.lin g')
    (hrep : a.toSmoothRepresentation.CompactDerivative) (hb : HasBumps E) :
    a.Regular := by
  have : RegularSpace G := he.isInducing.regularSpace
  have hp : a.SequentiallyProper := by
    intro g x y z hx hz
    obtain ⟨φ, v, hφ, hv⟩ := h.subseq _ (e ∘ g) (fun n => ⟨g n, rfl, rfl⟩) (hx.prodMk_nhds hz)
    obtain ⟨k, rfl⟩ := he.isClosed_range.mem_of_tendsto hv (.of_forall fun _ => ⟨_, rfl⟩)
    exact ⟨φ, k, hφ, he.tendsto_nhds_iff.mpr hv⟩
  refine ⟨hrep, hp, ?_, act_split a hp, hb⟩
  intro R
  obtain ⟨K, hK, hKi⟩ := h.tight R
  obtain ⟨C, hC⟩ := (he'.isProperMap.isCompact_preimage hK).bddAbove_image
    r.smooth_lin.continuous.norm.continuousOn
  refine ⟨C, ?_⟩
  intro g x hx hy
  obtain ⟨g', hg, heq⟩ := hr g
  rw [heq]
  apply hC
  refine ⟨g', ?_, rfl⟩
  rw [mem_preimage, ← hg]
  exact hKi (x, a.act g x) _ ⟨g, rfl, rfl⟩ (max_le hx hy)

end Yamabe.Gauge.Proper

end OAI
