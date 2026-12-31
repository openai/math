module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.Eval
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveGeneral
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Product of wave with a form, and vector-valued lift

Rapid decay absorbs moderate growth. After smoothing, a form is
represented by a Hilbert vector. This is norm-continuous in the group
argument: weak smoothness in the archimedean variable suffices by
uniform boundedness. These results give the bounds and continuity for
arena transfer.
-/

open Filter Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open LieTheory.Langlands

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma operator_continuousAt [CompleteSpace E]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → E →L[ℂ] F} {x : X} (h : ∀ v, DifferentiableAt ℝ (fun y => T y v) x) :
    ContinuousAt T x := by
  refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
  let S (i : ℕ) := ‖u i - x‖⁻¹ • (T (u i) - T x)
  have bdd (v) : ∃ C, ∀ i, ‖S i v‖ ≤ C := by
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun i => ‖S i v‖) := by
      obtain ⟨C, hC⟩ := (h v).hasFDerivAt.isBigO_sub.bound
      use max C 0
      change ∀ᶠ i in atTop, ‖S i v‖ ≤ _
      filter_upwards [hu.eventually hC] with i hi
      simp only [S, smul_apply, sub_apply, norm_smul,
        norm_inv, Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hzero : ‖u i - x‖ = 0
      · simp [hzero]
      · refine le_max_of_le_left ?_
        rwa [inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)), mul_comm]
    obtain ⟨C, hC⟩ := hb.bddAbove_range
    exact ⟨C, fun i => hC ⟨i, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus bdd
  have ht : Tendsto (fun i => ‖u i - x‖ * C) atTop (𝓝 0) := by
    simpa using (hu.sub_const x).norm.mul_const C
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht)
  change ‖T (u i) - T x‖ ≤ _
  by_cases he : u i = x
  · simp [he]
  · simpa only [S, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))] using hC i

open LieAlg

private lemma operator_continuous [CompleteSpace E] {G : Type*}
    [Group G] [TopologicalSpace G] [IsMatrixLie G]
    {T : G → E →L[ℂ] F} (h : ∀ v, Smooth (fun g => T g v)) : Continuous T := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have h' : ContinuousAt (fun X => T (g * exp X)) 0 :=
    operator_continuousAt fun v =>
      ContDiffAt.differentiableAt ((h v).isCAt g) (by simp)
  unfold ContinuousAt at h' ⊢
  rw [← map_mul_left_nhds_one g, ← map_nhds_exp, tendsto_map'_iff, tendsto_map'_iff]
  simpa [Function.comp_def] using h'

end

open MGL Source
open scoped InnerProductSpace ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {P : Source (MGL n (Adele F))}

local notation "G" => MGL n (Adele F)

private lemma continuous_level [Levels F n] {E : Type} [TopologicalSpace E]
    {m : ℕ} (hm : 0 < m) {f : G → E}
    (hl : ∀ g, ∀ k ∈ levelK n F m, f (g*k) = f g)
    (ha : ∀ g, Continuous fun a : ArchGL n F => f (g * ofArch a)) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hc : Continuous fun x => g⁻¹ * x := continuous_const.mul continuous_id
  have ht : Tendsto (fun x => MGL.finite (g⁻¹ * x)) (𝓝 g) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_finite.comp hc).tendsto g
  refine ((ha g).comp (continuous_arch.comp hc)).continuousAt.congr ?_
  filter_upwards [ht.eventually (Levels.openK hm)] with x hx
  change f (g * _) = _
  rw [← hl _ _ hx, mul_assoc, Function.comp_apply, ofArch_mul_finite, mul_inv_cancel_left]

variable {π : HilbRep (MGL n (Adele F))}

public lemma form_continuous [Levels F n] (r : AutoRealization π) (v : π.ASmooth) :
    Continuous (r.form v) := by
  obtain ⟨m, hm, hv⟩ := Levels.exists_level π v
  exact continuous_level hm (r.level hv) (fun g => (Levels.smooth π r v g).continuous)

variable {r : AutoRealization P.π} {S : AutoApprox n F}
  {ι : Type} {A : Arena P ι} {Q : Source (MGL n (Adele F))}

private lemma continuous_vec [Levels F n] (e : Evaluator r S A)
    (R : A.Play Q) (i : ℕ) : Continuous fun g => R.vec (e.β i g) := by
  refine continuous_level (S.m_pos i) (fun g k hk => ext_inner_right ℂ fun x => ?_) fun g => ?_
  · rw [e.inner, e.inner]
    exact (e.eval R).level (S.mem _ _ _) g k hk
  · let d := InnerProductSpace.toDual ℂ Q.π
    refine d.isometry.isEmbedding.continuous_iff.mpr (operator_continuous fun x => ?_)
    change Smooth fun a => ⟪R.vec (e.β i (g * ofArch a)), x⟫_ℂ
    simp only [e.inner]
    exact Levels.smooth _ _ _ g

public lemma qheight_induction (g : G) {p : ℝ → Prop}
    (h : IsClosed {x | p x}) (hγ : ∀ γ, p (height (rat γ * g))) :
    p (qheight g) :=
  closure_minimal (Set.range_subset_iff.mpr hγ) h
    (csInf_mem_closure (Set.range_nonempty _) ⟨1, Set.forall_mem_range.mpr fun _ => one_le_height _⟩)

variable [NeZero n] [HaveAutoGrowth] {a : ℝ → MGL n (Adele F) → ℂ}

/-- Uniform product bound. -/
public lemma IsWave.product_bound (ha : IsWave a) {T : Set ℝ} (hT : IsCompact T)
    {m : ℕ} (hm : 0 < m) (d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : Source G), P.π.Split →
      ∀ (r : AutoRealization P.π), P.π.IsSobolev d C r.eval →
      ∀ v ∈ P.π.aLevel m, ∀ t ∈ T, ∀ g, ‖a t g * r.form v g‖ ≤ K * P.π.aSemi d v := by
  obtain ⟨D, B, hB, h⟩ := HaveAutoGrowth.translate_bound n F d
  obtain ⟨K, hk⟩ := ha.rapid T hT D
  refine ⟨max K 0 * (C * B) * m ^ d, by positivity, fun P hs r hr v hv t ht g => ?_⟩
  have hu : ‖r.form v g‖ ≤ C * B * qheight (centered g) ^ D * m ^ d * P.π.aSemi d v := by
    refine qheight_induction (centered g)
      (p := fun u => ‖r.form v g‖ ≤ C * B * u ^ D * m ^ d * P.π.aSemi d v)
      (isClosed_le continuous_const (by fun_prop)) fun γ => ?_
    have hb := h P.unitary hC hr (MGL.rat γ * centered g) m hm v hv
    rw [← r.form_apply, r.rational, centered_apply, r.split_inv hs] at hb
    exact hb
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_comm (C * B), ← mul_assoc _ _ (C * B)]
  have := apply_nonneg (P.π.aSemi d) v
  gcongr
  exact (hk t ht g).trans (le_max_left _ _)

namespace Source.Evaluator

@[expose] public def field (e : Evaluator r S A) (a : ℝ → G → ℂ) (i : ℕ) (t : ℝ) (g : G) : A.V :=
  conj (a t g) • e.β i g

omit [NeZero n] [HaveAutoGrowth] in
public lemma inner_field (e : Evaluator r S A) (R : A.Play Q) (i t g x) :
    ⟪R.vec (e.field a i t g), x⟫_ℂ = a t g * (e.eval R).form (S.op Q.π i x) g := by
  rw [field, map_smul, inner_smul_left, e.inner, starRingEnd_self_apply]

public lemma good [Levels F n] (e : Evaluator r S A) (hs : P.π.Split) (ha : IsWave a) (i : ℕ) :
    A.Good (e.field a i) := by
  constructor
  · intro Q R
    simp only [field, map_smul]
    exact ha.continuous.star.smul ((continuous_vec e R i).comp continuous_snd)
  · intro T hT
    obtain ⟨d, C, hC, hr⟩ := e.bound
    obtain ⟨K, hK, hk⟩ := ha.product_bound hT (S.m_pos i) d hC.le
    obtain ⟨B, hB, hb⟩ := (P.transfers_cut S i).semi_bound d
    refine ⟨K * B, ?_⟩
    intro Q R t ht g
    rw [← (InnerProductSpace.toDual ℂ Q.π).norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK hB) fun x => ?_
    change ‖⟪_, x⟫_ℂ‖ ≤ _
    rw [e.inner_field, mul_assoc]
    exact (hk Q (R.split hs) _ (hr R) _ (S.mem _ _ _) t ht g).trans
      (mul_le_mul_of_nonneg_left (hb R.toInterpret x) hK)

end Source.Evaluator

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
