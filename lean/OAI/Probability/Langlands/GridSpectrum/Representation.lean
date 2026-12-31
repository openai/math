module

public import OAI.Probability.Langlands.GridSpectrum.Noise

/-!
# Separately exchangeable grid representation for stable bits

We record only the independence needed: pairwise within rows/columns and
independence of whole sequences from one another.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace OAI.Probability.Langlands.GridSpectrum


def bitsOf (b : Label × Label → Bool) (s : Ω) : Square Bool :=
  fun i j ↦ b (X i s, Y j s)

@[fun_prop]
lemma measurable_bitsOf {b : Label × Label → Bool} (mb : Measurable b) :
    Measurable (bitsOf b) := by
  unfold bitsOf; fun_prop

def rows (s : Ω) := fun i ↦ X i s
def cols (s : Ω) := fun j ↦ Y j s

@[fun_prop] lemma mrows : Measurable rows := by unfold rows; fun_prop
@[fun_prop] lemma mcols : Measurable cols := by unfold cols; fun_prop

structure Rep where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  b : Label × Label → Bool
  mb : Measurable b
  indep : IndepFun rows cols P
  px : Pairwise (fun i j ↦ IndepFun (X i) (X j) P)
  py : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) P)
  ex (i : ℕ) : P.map (X i) = P.map (X 0)
  ey (j : ℕ) : P.map (Y j) = P.map (Y 0)

attribute [instance] Rep.prob

def Rep.law (r : Rep) := r.P.map (bitsOf r.b)

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma indep_given (he : Exchangeable μ) :
    ∀ᵐ z ∂μ.map core, IndepFun rows cols (condDistrib id core μ z) := by
  let T := reindex (α := ℝ) id wash
  have cell (a k : ℕ) : Measurable[obs core] (fun s ↦ T s (neg a) k) := by
    obtain ⟨b, e⟩ := wash_mem k
    simp only [T, reindex, id_eq, e]
    exact see_core _ _
  have h : Contract μ core rows T := by
    refine ⟨he.mp (Function.Embedding.refl _) _, ?_, ?_⟩
    · ext; simp [rows, X, T, reindex, wash_half]
    · exact see_pi fun _ ↦ see_pi fun _ ↦ cell _ _
  exact h.indep mcore mrows mcols (see_pi fun _ ↦ see_pi fun _ ↦ cell _ _)

lemma pair_given (he : Exchangeable μ) :
    ∀ᵐ z ∂μ.map core, ∀ a b, a ≠ b →
      IndepFun (lbl a) (lbl b) (condDistrib id core μ z) := by
  refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ ?_
  obtain ⟨T, h, mv⟩ := he.contract_label a
  by_cases hab : a = b
  · simp [hab]
  · simpa only [hab, ne_eq, not_false_eq_true, true_implies] using
      h.indep mcore (mlbl a) (mlbl b) (mv b (Ne.symm hab))

lemma sample_given (he : Exchangeable μ) (hd : Dissociated μ) :
    ∀ᵐ z ∂μ.map core, (condDistrib id core μ z).map sample = μ := by
  have d : Disjoint (range neg) (range pos) := by
    rw [disjoint_left]
    rintro _ ⟨j,rfl⟩ ⟨i,e⟩
    exact pos_ne_neg _ _ e
  have e : μ.map sample = μ := (he.mp pos pos).map_eq
  simpa only [e] using given_map_indep mcore msample (hd _ _ _ _ d d)

/-- Representation given bit determinism on the positive subarray.
Allows for other sources of determinism (as in Paper 5). -/
theorem representation_of_bit (he : Exchangeable μ) (hd : Dissociated μ)
    {t : ℝ} (d : ∃ b : Ctx → Bool, Measurable b ∧ ∀ᵐ s ∂μ,
      threshold t (sample s) = fun i j ↦ b (ctx i j s)) :
    ∃ r : Rep, r.law = μ.map (threshold t) := by
  obtain ⟨b, mb, hb⟩ := d
  have ae' : ∀ᵐ z ∂μ.map core, ∀ᵐ s ∂condDistrib id core μ z,
      threshold t (sample s) = bitsOf (fun p ↦ b (z,p)) s := by
    refine given_ae mcore (measurableSet_eq_fun ?_ ?_) hb
    · fun_prop
    · unfold bitsOf; fun_prop
  have hx := ae_all_iff.mpr fun i ↦ given_map_of_aemeasurable (μ := μ) (c := core) (by fun_prop) (mX i)
  have hy := ae_all_iff.mpr fun j ↦ given_map_of_aemeasurable (μ := μ) (c := core) (by fun_prop) (mY j)
  have : IsProbabilityMeasure (μ.map core) := inferInstance
  obtain ⟨z, eq, hi, hp, es, ex, ey⟩ := (ae'.and ((indep_given he).and ((pair_given he).and
    ((sample_given he hd).and (hx.and hy))))).exists
  have ex' (i : ℕ) : (condDistrib id core μ z).map (X i) =
      (condDistrib id core μ z).map (X 0) := by
    have e : condDistrib (X 0) core μ = condDistrib (X i) core μ :=
      condDistrib_eq_of_map (map_move he (mcore.prodMk (mX _)) i i (fun s ↦ by simp))
    rw [ex, ex, e]
  have ey' (j : ℕ) : (condDistrib id core μ z).map (Y j) =
      (condDistrib id core μ z).map (Y 0) := by
    have e : condDistrib (Y 0) core μ = condDistrib (Y j) core μ :=
      condDistrib_eq_of_map (map_move he (mcore.prodMk (mY _)) j j (fun s ↦ by simp))
    rw [ey, ey, e]
  refine ⟨⟨_, inferInstance, (fun p ↦ b (z,p)), by fun_prop, hi,
    fun {i j} h ↦ hp (.inl i) (.inl j) (by simpa),
    fun {i j} h ↦ hp (.inr i) (.inr j) (by simpa), ex', ey'⟩, ?_⟩
  conv_rhs => rw [← es, Measure.map_map (measurable_threshold t) msample]
  exact (Measure.map_congr eq).symm

theorem representation (he : Exchangeable μ) (hd : Dissociated μ)
    (hs : Stable μ) (t : ℝ) :
    ∃ r : Rep, r.law = μ.map (threshold t) := by
  exact representation_of_bit he hd (deterministic_bit he hs t)

end OAI.Probability.Langlands.GridSpectrum
