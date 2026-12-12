module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeasurableFields
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The theatre exists

Copied and adapted from Heat.Fields, as for Dome.
Consolidated: general reference predicates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal
open Filter
open scoped Topology ENNReal unitInterval
open Heat (gap gap_self gap_nonneg gap_comm gap_triangle)

open Metric

universe u

section
variable
  {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  [SecondCountableTopology S] [BorelSpace S]
  {T : Type} [TopologicalSpace T]
  {p : T → S} {μ : Measure S}
  {X : Type u} [MetricSpace X]
  {ρ : deck p →* (X ≃ᵢ X)}

namespace Tuning

variable {G : (T → X) → Prop} (hc : Tuning μ ρ G)
include hc

section

variable [CompleteSpace X]

omit [SecondCountableTopology S] in
private lemma complete_pointwise (f : ℕ → T → X) (hf : ∀ i, G (f i))
    (h : Summable (fun n => d₂ μ p (f n) (f (n + 1)))) :
    ∃ a, Heard μ ρ a ∧
      ∀ᵐ x ∂μ, ∀ y, p y = x → Tendsto (fun n => f n y) atTop (𝓝 (a y)) := by
  classical
  let P (x : S) := Summable fun n => ‖gap p (f n) (f (n+1)) x‖
  have hae : ∀ᵐ x ∂μ, P x := by
    refine summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (by norm_num)
      ?_
    simp_rw [fun i => gap_norm hc (hf i) (hf (i+1))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => d₂_nonneg _ _ _ _) h]
    exact ENNReal.ofReal_ne_top
  have ex (y : T) : ∃ a : X, (P (p y) → Tendsto (fun n => f n y) atTop (𝓝 a)) ∧
      (¬ P (p y) → a = f 0 y) := by
    by_cases hy : P (p y)
    · obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_dist_le_of_summable (f := fun n => f n y) _ (fun n => by
          rw [gap_apply hc.curtain (hc.hear (hf n)).eqv (hc.hear (hf (n+1))).eqv]
          exact Real.le_norm_self _) hy)
      exact ⟨a, fun _ => ha, by intro; contradiction⟩
    · exact ⟨_, by intro; contradiction, fun _ => rfl⟩
  choose a ha he using ex
  refine ⟨a, ⟨?_,?_⟩, hae.mono (by rintro x hx y rfl; exact ha y hx)⟩
  · intro γ y
    by_cases h : P (p y)
    · refine tendsto_nhds_unique (ha _ (by rwa [deck_act γ]))
        ((((ρ γ).continuous.tendsto _).comp (ha y h)).congr' ?_)
      exact .of_forall fun i => ((hc.hear (hf i)).eqv γ y).symm
    · rw [he _ (by rwa [deck_act γ]), he y h]
      exact (hc.hear (hf 0)).eqv γ y
  · intro s hs c hcon hl
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hc.hear (hf i)).patch s hs c hcon hl) ?_
    filter_upwards [ae_restrict_mem hs.measurableSet, ae_restrict_of_ae hae] with x hx hp
    exact ha _ (by rwa [hl x hx])

private lemma bound_seq (B : ℕ → ℝ) (hn : ∀ i, 0 ≤ B i) (hs : Summable B)
    (f : ℕ → T → X) (hf : ∀ i, G (f i))
    (h : ∀ i j, i ≤ j → d₂ μ p (f i) (f j) ≤ B i) :
    ∃ a, G a ∧ Tendsto (fun n => d₂ μ p (f n) a) atTop (𝓝 0) := by
  obtain ⟨a,va,ha⟩ := complete_pointwise hc f hf <|
    hs.of_nonneg_of_le (fun _ => d₂_nonneg _ _ _ _) (fun _ => h _ _ (Nat.le_succ _))
  have fat (i) : eLpNorm (gap p (f i) a) 2 μ ≤ ENNReal.ofReal (B i) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun j => (hc.mem (hf i) (hf j)).aestronglyMeasurable) _
      ((hc.hear (hf i)).gap_meas hc.curtain va) ?_).trans
      (liminf_le_of_frequently_le (Eventually.frequently ?_))
    · filter_upwards [ha] with x hx
      obtain ⟨y,rfl⟩ := hc.curtain.surj x
      rw [gap_apply hc.curtain (hc.hear (hf i)).eqv va.eqv]
      simp_rw [fun j => gap_apply hc.curtain (hc.hear (hf i)).eqv (hc.hear (hf j)).eqv]
      exact tendsto_const_nhds.dist (hx y rfl)
    · filter_upwards [eventually_ge_atTop i] with j hj
      rw [gap_norm hc (hf i) (hf j)]
      exact ENNReal.ofReal_le_ofReal (h i j hj)
  have song : G a := hc.near va (hf 0) (by
      rw [gap_comm]
      exact (fat 0).trans_lt ENNReal.ofReal_lt_top)
  exact ⟨a,song,squeeze_zero (fun _ => d₂_nonneg _ _ _ _)
    (fun i => (ENNReal.ofReal_le_ofReal_iff (hn i)).mp
      (by rw [← gap_norm hc (hf i) song]; exact fat i)) hs.tendsto_atTop_zero⟩

end

private structure Rep (G : (T → X) → Prop) where
  f : T → X
  hf : G f

lemma perform [CompleteSpace X] [Space X] :
    ∃ (Q : Type u) (_ : MetricSpace Q) (_ : CompleteSpace Q) (_ : Space Q)
      (pt : ∀ f, G f → Q),
      (∀ x, ∃ f hf, pt f hf = x) ∧
      (∀ ⦃f h⦄ hf hh, dist (pt f hf) (pt h hh) = d₂ μ p f h) ∧
      (∀ ⦃f h⦄ hf hh t, chord (pt f hf) (pt h hh) t = pt _ (hc.mix hf hh t)) := by
  let : PseudoMetricSpace (Rep G) := {
    dist x y := d₂ μ p x.f y.f
    dist_self x := d₂_self ..
    dist_comm x y := d₂_comm ..
    dist_triangle x y z := d₂_triangle hc x.hf y.hf z.hf }
  have : CompleteSpace (Rep G) := by
    let B := fun i : ℕ => (1/2:ℝ)^i
    have hb i : 0 < B i := by unfold B; positivity
    refine Metric.complete_of_convergent_controlled_sequences B hb fun f h => ?_
    obtain ⟨a,ha,hl⟩ := bound_seq hc B (fun i => (hb i).le)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ (fun i => (f i).hf) (fun i j hj => (h i i j le_rfl hj).le)
    exact ⟨⟨a,ha⟩,tendsto_iff_dist_tendsto_zero.mpr hl⟩
  let Q := SeparationQuotient (Rep G)
  let pt (f : T → X) (hf : G f) : Q := SeparationQuotient.mk ⟨f,hf⟩
  have surj (x : Q) : ∃ f, ∃ hf, pt f hf = x := by
    obtain ⟨⟨f,hf⟩,rfl⟩ := SeparationQuotient.surjective_mk x
    exact ⟨f,hf,rfl⟩
  have d {f h} (hf : G f) (hh : G h) :
      dist (pt _ hf) (pt _ hh) = d₂ μ p f h := SeparationQuotient.dist_mk ..
  have e {f h} (hf : G f) (hh : G h) (t : I) (z : Q) :
      dist z (pt _ (hc.mix hf hh t)) ^ 2 ≤
      (1 - (t : ℝ)) * dist z (pt _ hf) ^ 2 + t * dist z (pt _ hh) ^ 2 -
      (1 - (t : ℝ)) * t * dist (pt _ hf) (pt _ hh) ^ 2 := by
    obtain ⟨a,ha,rfl⟩ := surj z
    simp only [d]
    exact cn_field hc hf hh t ha
  have : Space Q := ⟨by
    intro x y t
    obtain ⟨f,hf,rfl⟩ := surj x
    obtain ⟨h,hh,rfl⟩ := surj y
    exact ⟨_, e hf hh t⟩⟩
  exact ⟨Q,inferInstance,inferInstance,this,pt,surj,@d,
    fun _ _ hf hh t => dist_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm
      ((e hf hh t _).trans (by rw [dist_chord_left, dist_chord_right]; exact le_of_eq (by ring)))
      (sq_nonneg _)⟩

end Tuning

variable [CompactSpace S] [IsFiniteMeasure μ]

private lemma fieldSpace [CompleteSpace X] [Space X] (hc : Curtain p)
    (hr : ∃ f, Moving ρ f) : Nonempty (EquivariantFields μ ρ) := by
  classical
  obtain ⟨r,hr⟩ := hr
  have t := tune_song hc (μ := μ) (ρ := ρ)
  obtain ⟨Q,m,c,s,F,surj,d,ch⟩ := t.perform
  let pt (f : T → X) := if hf : EvaluationDiagram μ ρ f then F f hf else F r hr.song
  have e {f} (hf : EvaluationDiagram μ ρ f) : pt f = F f hf := dite_eq_left hf
  exact ⟨{
    Q := Q
    pt := pt
    surj x := by obtain ⟨f,hf,rfl⟩ := surj x; exact ⟨f,hf,e hf⟩
    song := Moving.song
    gap_apply _ _ := fun hf hh => gap_apply hc hf.eqv hh.eqv
    integrable _ _ := t.gap_int
    chord_sq _ _ := t.mix
    dist_pt _ _ := fun hf hh => by rw [e hf,e hh,d,d₂_sq]
    pt_eq _ _ := fun hf hh => dist_eq_zero.symm.trans (by rw [e hf,e hh,d,t.d₂_eq_zero hf hh])
    chord_pt _ _ := fun hf hh u => by rw [e hf,e hh,e (t.mix hf hh u),ch]
  }⟩

end

theorem FieldSpaceLaw.of_prerequisites : FieldSpaceLaw.{u} where
  theatre := by
    intros; exact fieldSpace (by assumption) (by assumption)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
