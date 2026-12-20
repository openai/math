module

public import OAI.NumberTheory.RankCircuits.Bose.Formula
public import OAI.NumberTheory.RankCircuits.Bose.Doubling

/-!
# Echoes
Asymptotics for differences of thermal costs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose.Air
open MeasureTheory Momentum Chip Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} {K S : Type} [Field K]

/-- Behavior of a model cost at positive and large temperatures. -/
structure Echo (A : Air ι E K S) (f : ι → ℝ → ℝ) (w : ι → ℝ) (g : E → ℝ) :
    Prop where
  doubles : ∃ c, ∀ i, Doubles (f i) (w i) c
  continuous : Continuous g
  integrable (T : ℝ) : 0 < T → Integrable g (ν E T)
  fixed (t : ι → ℝ) {T : ℝ} : 0 < T → Tendsto t A.u (𝓝 T) →
    Tendsto (fun i => f i (t i)) A.u (𝓝 (∫ k, g k ∂ν E T))

open scoped Classical

variable (A : Air ι E K S)

lemma echo (hd : Doubling S K) {r : Pair E} {F} (h : Good r F) :
    A.Echo (fun i t => thermal (A.price i) (A.site i) t r F)
      (fun i => A.width i ((sites r F).image (A.site i))) (gain r F) where
  doubles :=
    let ⟨c,hc⟩ := hd r F h
    ⟨c,fun _ => hc _ _⟩

  continuous := gain_continuous ..
  integrable _ hp := (A.formula hp tendsto_const_nhds h).1
  fixed _ _ hp ht := (A.formula hp ht h).2

variable {A} {f f' : ι → ℝ → ℝ} {w w' : ι → ℝ} {g g' : E → ℝ}

namespace Echo

omit [BorelSpace E] in
lemma sub (h : A.Echo f w g) (h' : A.Echo f' w' g') :
    A.Echo (f-f') (w-w') (g-g') where
  doubles :=
    let ⟨_,h⟩ := h.doubles
    let ⟨_,h'⟩ := h'.doubles
    ⟨_,fun i => (h i).sub (h' i)⟩
  continuous := h.continuous.sub h'.continuous
  integrable T hp := (h.integrable T hp).sub (h'.integrable T hp)
  fixed t _ hp ht := by
    change Tendsto _ _ (𝓝 (∫ k, g k - g' k ∂ν E _))
    rw [integral_sub (h.integrable _ hp) (h'.integrable _ hp)]
    exact (h.fixed t hp ht).sub (h'.fixed t hp ht)

lemma defect_bound (h : A.Echo f w g) {M} (hb : ∀ k, |g k| ≤ M)
    (T : ℝ) (hp : 0 < T) :
    Integrable g (Λ E) ∧ |(∫ k, g k ∂ν E T) - (∫ k, g k ∂Λ E)| ≤ M/T := by
  have hm := defect_univ_le E T

  have : IsFiniteMeasure (defect E T) := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  have hi : Integrable g (defect E T) :=
    .of_bound h.continuous.aestronglyMeasurable M (.of_forall hb)
  rw [Λ_eq _ hp, integral_add_measure (h.integrable T hp) hi, sub_add_cancel_left,abs_neg]
  refine ⟨(h.integrable T hp).add_measure hi, ?_⟩
  rw [div_eq_mul_inv]
  refine (norm_integral_le_of_norm_le_const (f:=g) (μ:=defect E T) (.of_forall hb)).trans
    (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hb 0)))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal (by positivity))


lemma hot (h : A.Echo f w g) (hb : ∃ M, ∀ k, |g k| ≤ M)
    (hw : ∀ᶠ i in A.u, w i = 0)
    {t : ι → ℝ} (ht : Tendsto t A.u atTop) :
    Integrable g (Λ E) ∧ Tendsto (fun i => f i (t i)) A.u (𝓝 (∫ k, g k ∂Λ E)) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨c,hc⟩ := h.doubles
  refine ⟨(h.defect_bound hM 1 zero_lt_one).1, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  obtain ⟨R,hR,hsmall⟩ : ∃ R, 0 < R ∧ (2*c+M)/R < ε/2 :=
    ((eventually_gt_atTop _).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const
      (half_pos hε))).exists
  have split t (h : R ≤ t) : ∃ s ∈ Set.Icc R (2*R), ∃ n : ℕ, t = 2^n * s := by
    obtain ⟨n,h1,h2⟩ := exists_nat_pow_near ((le_div_iff₀ hR).mpr (by simpa)) one_lt_two
      (x:=t/R)
    rw [pow_succ] at h2
    refine ⟨t/2^n, ⟨?_,?_⟩, n,by field_simp⟩ <;> field_simp at * <;> linarith

  choose! s hs he using fun i (h : R ≤ t i) => split (t i) h
  have hevent := ht.eventually (eventually_ge_atTop R)
  obtain ⟨T,hT,hlim⟩ := (isCompact_Icc (a:=R) (b:=2*R)).ultrafilter_le_nhds
    (A.u.map s) (le_principal_iff.mpr (hevent.mono hs))
  have hp := hR.trans_le hT.1
  have tend := Metric.tendsto_nhds.mp (h.fixed s hp hlim) _ (half_pos hε)
  filter_upwards [tend,hevent,hw] with i hi hti hwi
  obtain ⟨n,en⟩ := he i hti
  have hv := ((hc i).iter n _ (hR.trans_le (hs i hti).1)).trans
    (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (hc i).nonneg) hR (hs i hti).1)
  rw [← en,hwi,zero_mul,sub_zero,← Real.dist_eq] at hv
  have hu := (h.defect_bound hM T hp).2.trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hM 0)) hR hT.1)
  rw [← Real.dist_eq] at hu
  refine (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hv hi) hu).trans ?_)
  rw [add_div] at hsmall
  linarith

end Echo

lemma Echo.pin (h : A.Echo f w g) (hb : ∃ M, ∀ k, |g k| ≤ M)
    {v : ι → ℝ} (c : ℝ)
    (hfv : ∀ T : ℝ, 0 < T → ∀ᶠ i in A.u, |f i T - v i| ≤ c/T) :
    Tendsto v A.u (𝓝 (∫ k, g k ∂Λ E)) := by
  obtain ⟨M,hM⟩ := hb
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨T,hT,hsmall⟩ : ∃ T, 0 < T ∧ (c+M)/T < ε/2 :=
    ((eventually_gt_atTop _).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const
      (half_pos hε))).exists
  have tend := Metric.tendsto_nhds.mp (h.fixed _ hT tendsto_const_nhds) _ (half_pos hε)
  filter_upwards [tend,hfv T hT] with i hi hv
  have hu := (h.defect_bound hM T hT).2
  rw [← Real.dist_eq] at hu hv
  rw [dist_comm] at hv
  refine (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hv hi) hu).trans ?_)
  rw [add_div] at hsmall
  linarith
