module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.ConvexOrder
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compact moments

Sublevels of an integral with a coercive continuous nonnegative
cost are compact in the weak topology; on square sublevels the
integrals with linear growth are continuous. Applications to calls.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def HasCost (f : X → ℝ) (μ : ProbabilityMeasure X) (a : ℝ) : Prop :=
  Integrable f (μ : Measure X) ∧ (∫ x, f x ∂μ) ≤ a

variable {f : X → ℝ} (hf : Continuous f) (f0 : ∀ x, 0 ≤ f x)

include hf f0

lemma hasCost_iff (μ : ProbabilityMeasure X) (a : ℝ) :
    HasCost f μ a ↔
    ∀ g : X →ᵇ ℝ, (∀ x, g x ≤ f x) → (∫ x, g x ∂μ) ≤ a := by
  refine ⟨fun h g lg => (integral_mono (g.integrable _) h.1 lg).trans h.2,
    fun h => ?_⟩
  have a0 : 0 ≤ a := by simpa using h 0 f0
  have e : (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) ≤ ENNReal.ofReal a := by
    let g (n : ℕ) : X →ᵇ ℝ := ⟨⟨fun x => min (f x) n, hf.min continuous_const⟩,
      ↑n - 0, by
        intro x y
        exact Real.dist_le_of_mem_Icc
          ⟨le_min (f0 _) (by positivity), min_le_right ..⟩
          ⟨le_min (f0 _) (by positivity), min_le_right ..⟩⟩
    have lg (n) (x) : g n x ≤ f x := min_le_left ..
    refine (lintegral_mono (g := fun x => ⨆ n, ENNReal.ofReal (g n x)) ?_).trans ?_
    · intro x
      obtain ⟨n,hx⟩ := exists_nat_ge (f x)
      exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hx))
    · rw [lintegral_iSup (fun n => (g n).continuous.measurable.ennreal_ofReal)
        (fun i j hij x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hij)))]
      refine iSup_le fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((g n).integrable _)
        (.of_forall fun _ => le_min (f0 _) (by positivity))]
      exact ENNReal.ofReal_le_ofReal (h _ (lg n))
  have b : Integrable f (μ : Measure X) :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall f0)).mpr
      (e.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal b (.of_forall f0)] at e
  exact ⟨b, (ENNReal.ofReal_le_ofReal_iff a0).mp e⟩

lemma closed_hasCost :
    IsClosed {p : ProbabilityMeasure X × ℝ | HasCost f p.1 p.2} := by
  simp only [hasCost_iff hf f0, ofPred_forall]
  refine isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_le ?_ continuous_snd
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp continuous_fst

lemma HasCost.limit {ι : Type*} {u : Filter ι} [u.NeBot]
    {μ : ProbabilityMeasure X} {m : ι → ProbabilityMeasure X} {A : ℝ} {a : ι → ℝ}
    (l : Tendsto m u (𝓝 μ)) (k : Tendsto a u (𝓝 A))
    (h : ∀ᶠ i in u, HasCost f (m i) (a i)) :
    HasCost f μ A :=
  (closed_hasCost hf f0).mem_of_tendsto (l.prodMk_nhds k) h

lemma compact_hasCost [T2Space X]
    (K : ∀ R, IsCompact {x | f x ≤ R}) (A : ℝ) :
    IsCompact {μ | HasCost f μ A} := by
  have cl : IsClosed {μ | HasCost f μ A} :=
    (closed_hasCost hf f0).preimage (continuous_id.prodMk continuous_const)
  rw [← cl.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε he
  obtain ⟨r, _, hr, re⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  have p : 0 < r := ENNReal.ofReal_pos.mp hr
  obtain ⟨R,hR⟩ := exists_gt (max 0 (A / r))
  rw [max_lt_iff, div_lt_iff₀ p] at hR
  refine ⟨_, K R, ?_⟩
  rintro _ ⟨μ,⟨k,h⟩,rfl⟩
  refine (measure_mono (t := {x | R ≤ f x}) fun x hx => show R ≤ f x from le_of_not_ge hx).trans ?_
  refine le_trans ?_ re.le
  rw [← ofReal_measureReal (μ := (μ : Measure X))]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_mul_le_mul_left
    (((mul_meas_ge_le_integral_of_nonneg (.of_forall f0) k R).trans h).trans hR.2.le)
    hR.1

variable {ι : Type*} {u : Filter ι} [u.NeBot]
  {μ : ProbabilityMeasure X} {m : ι → ProbabilityMeasure X} {A : ℝ} {a : ι → ℝ}
  (l : Tendsto m u (𝓝 μ)) (k : Tendsto a u (𝓝 A))
  (h : ∀ᶠ i in u, HasCost f (m i) (a i))
  {g : X → ℝ}

omit hf f0 [TopologicalSpace X] [BorelSpace X] in
lemma HasCost.integrable {c d : ℝ} (H : HasCost f μ A)
    (hg : Measurable g) (hg' : ∀ x, |g x| ≤ c * f x + d) :
    Integrable g (μ : Measure X) :=
  ((H.1.const_mul c).add (integrable_const d)).mono' hg.aestronglyMeasurable
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hg' _)

include l k h

private lemma upper_side (cg : Continuous g)
    (b : ∀ ε : ℝ, 0 < ε → ∃ c d : ℝ, 0 ≤ c ∧ (∀ x, |g x| ≤ c * f x + d) ∧
      c * (A - ∫ x, f x ∂μ) < ε)
    (t : ℝ) (ht : (∫ x, g x ∂μ) < t) :
    ∀ᶠ i in u, (∫ x, g x ∂(m i)) < t := by
  obtain ⟨c,d,c0,gb,sl⟩ := b _ (sub_pos.mpr ht)
  let q x := c * f x + d - g x
  have n (x) : 0 ≤ q x := sub_nonneg.mpr (le_trans (le_abs_self _) (gb x))
  have form {ν : ProbabilityMeasure X} {v : ℝ} (H : HasCost f ν v) (w : ℝ) :
      HasCost q ν w ↔ c * (∫ x, f x ∂ν) + d - (∫ x, g x ∂ν) ≤ w := by
    have gi := H.integrable cg.measurable gb
    have fi := H.1.const_mul c
    have di : Integrable (fun _ : X => d) (ν : Measure X) := integrable_const _
    have qi : Integrable q (ν : Measure X) := (fi.add di).sub gi
    rw [HasCost, and_iff_right qi]
    dsimp [q]
    rw [integral_sub, integral_add fi di, integral_const_mul]
    · simp
    · exact fi.add di
    · exact gi
  have neg : ¬HasCost q μ (c * A + d - t) := by
    rw [form (HasCost.limit hf f0 l k h)]
    linarith
  have ev : ∀ᶠ i in u, ¬HasCost q (m i) (c * a i + d - t) :=
    (l.prodMk_nhds (((k.const_mul c).add_const d).sub_const t)).eventually
      ((closed_hasCost (by unfold q; fun_prop) n).isOpen_compl.mem_nhds neg)
  filter_upwards [ev,h] with i e hi
  rw [form hi] at e
  linarith [mul_le_mul_of_nonneg_left hi.2 c0]

/-- Weak convergence with controlled cost upgrades integral convergence
for (i) subcost growth, or (ii) linear-in-cost growth with no cost escape.
Also quantify both via a single slack condition. -/
lemma tendsto_integral_of_cost (cg : Continuous g)
    (b : ∀ ε : ℝ, 0 < ε → ∃ c d : ℝ, 0 ≤ c ∧ (∀ x, |g x| ≤ c * f x + d) ∧
      c * (A - ∫ x, f x ∂μ) < ε) :
    Tendsto (fun i => ∫ x, g x ∂(m i)) u (𝓝 (∫ x, g x ∂μ)) := by
  refine tendsto_order.2 ⟨fun t ht => ?_, upper_side hf f0 l k h cg b⟩
  simpa [integral_neg] using upper_side hf f0 l k h (g := fun x => -g x) cg.neg
    (by simpa using b) (-t) (by rwa [integral_neg, neg_lt_neg_iff])

lemma tendsto_integral_of_subcost (cg : Continuous g)
    (b : ∀ c : ℝ, 0 < c → ∃ d : ℝ, ∀ x, |g x| ≤ c * f x + d) :
    Tendsto (fun i => ∫ x, g x ∂(m i)) u (𝓝 (∫ x, g x ∂μ)) := by
  refine tendsto_integral_of_cost hf f0 l k h cg fun ε he => ?_
  obtain ⟨c,hc,e⟩ : ∃ c : ℝ, 0 < c ∧ c * (A - ∫ x, f x ∂μ) < ε :=
    ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
      (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const
      (A - ∫ x, f x ∂μ)).eventually (gt_mem_nhds (by simpa using he)))).exists
  obtain ⟨d,hd⟩ := b c hc
  exact ⟨c,d,hc.le,hd,e⟩

end

section
variable {ι : Type*} {u : Filter ι}
  {μ : ProbabilityMeasure ℝ} {m : ι → ProbabilityMeasure ℝ} {A : ℝ}

lemma compact_second (A : ℝ) : IsCompact {μ : ProbabilityMeasure ℝ | HasCost (·^2) μ A} := by
  refine compact_hasCost (by fun_prop) (fun _ => sq_nonneg _) (fun R => ?_) A
  refine (isCompact_Icc (a := -(R+1)) (b := R+1)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun x (hx : x^2 ≤ R) => ?_
  constructor <;> nlinarith [sq_nonneg (x+1), sq_nonneg (x-1)]

lemma HasCost.first (h : HasCost (·^2) μ A) : Integrable id (μ : Measure ℝ) := by
  apply h.integrable (c := 1) (d := 1) measurable_id
  intro x
  rw [id_eq, abs_le]
  constructor <;> nlinarith [sq_nonneg (x+1), sq_nonneg (x-1)]

lemma tendsto_curve_second [u.NeBot] (l : Tendsto m u (𝓝 μ))
    (h : ∀ᶠ i in u, HasCost (·^2) (m i) A) (s : ℝ) :
    Tendsto (fun i => curve (m i) s) u (𝓝 (curve μ s)) := by
  refine tendsto_integral_of_subcost (by fun_prop) (fun _ => sq_nonneg _) l
    tendsto_const_nhds h (by fun_prop) (fun c hc => ⟨1/c + |s|, ?_⟩)
  intro x
  rw [abs_of_nonneg (posPart_nonneg _)]
  refine max_le ?_ (by positivity)
  field_simp
  nlinarith [sq_nonneg (c*x-1), neg_le_abs s]

lemma weak_of_curve (g : Integrable id (μ : Measure ℝ))
    (h : ∀ᶠ i in u, HasCost (·^2) (m i) A)
    (c : ∀ s, Tendsto (fun i => curve (m i) s) u (𝓝 (curve μ s))) :
    Tendsto m u (𝓝 μ) := by
  rw [tendsto_iff_ultrafilter]
  intro w hw
  obtain ⟨ν,hν,l⟩ := (compact_second A).ultrafilter_le_nhds' (w.map m) (hw h)
  change Tendsto m w (𝓝 ν) at l
  change HasCost (·^2) ν A at hν
  have e : ν = μ := by
    apply Subtype.ext
    change (ν : Measure ℝ) = μ
    exact curve_inj_of_integrable (integrable_excess hν.first) (integrable_excess g)
      (funext fun s => tendsto_nhds_unique (tendsto_curve_second l (h.filter_mono hw) s)
        ((c s).mono_left hw))
  exact e ▸ l

end

end OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
