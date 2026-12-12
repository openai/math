module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.JointMean

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Places Tensor Tensor.Flat Filter Topology

variable {v : Profile}

/-- From countably many asymptotic tests in mean, deduce existence of
high-mass sets of samples giving convergence on every test separately. -/
def JointConcentration (v : Profile) (p : Law → Prop) {κ : Type*} (f : κ → (t : ℝ) → Sample v t → ℝ) :=
  ∃ good : (t : ℝ) → Set (Sample v t),
    (∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] 0, ∀ μ : Law, p μ → ∀ b : JointMean μ v t,
      1 - δ ≤ b.arch ((good t).indicator (fun _ => 1))) ∧
    (∀ k : κ, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] 0, ∀ s ∈ good t, |f k t s| < δ)

/-- Convergence to zero in clipped mean along temperature sequences. -/
def Soft (v : Profile) (p : Law → Prop) (f : (t : ℝ) → Sample v t → ℝ) :=
  ∀ (t : ℕ → ℝ), (∀ i, 0 < t i) → Tendsto t (hyperfilter ℕ) (𝓝 0) →
    ∀ μ : ℕ → Law, (∀ i, p (μ i)) →
      ∀ b : ∀ i, JointMean (μ i) v (t i),
        Tendsto (fun i => (b i).arch fun s => min 1 |f (t i) s|) (hyperfilter ℕ) (𝓝 0)

variable {p : Law → Prop} {κ : Type*} {f : κ → (t : ℝ) → Sample v t → ℝ}

/-- Finite families of soft tests have uniformly small expected total clipped error. -/
private lemma total (hf : ∀ k, Soft v p (f k)) (A : Finset κ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ μ : Law, p μ → ∀ b : JointMean μ v t,
      b.arch (fun s => ∑ k ∈ A, min 1 |f k t s|) ≤ δ := by
  by_contra! h
  obtain ⟨t, ht, hh⟩ := exists_seq_forall_of_frequently h
  choose μ hμ b hb using hh
  have ht' := (ht.mono_left Nat.hyperfilter_le_atTop).mono_right nhdsWithin_le_nhds
  have he : Tendsto (fun i => (b i).arch fun s => ∑ k ∈ A, min 1 |f k (t i) s|)
      (hyperfilter ℕ) (𝓝 0) := by
    simp_rw [mean_sum]
    simpa using tendsto_finsetSum A fun k _ =>
      hf k t (fun i => (b i).tpos) ht' μ hμ b
  exact hδ.not_ge <| ge_of_tendsto' he fun i => (hb i).le

/-- Markov's inequality for the bath mean (form for a high mass conclusion). -/
lemma markov {μ : Law} {t : ℝ} (b : JointMean μ v t) {g : Sample v t → ℝ}
    (lg : SampleLogBounded g) (ng : ∀ s, 0 ≤ g s)
    {r δ : ℝ} (hr : 0 < r) (hg : b.arch g ≤ δ * r) :
    1 - δ ≤ b.arch ({s | g s < r}.indicator (fun _ => 1)) := by
  let A := {s | g s < r}
  have l := (SampleLogBounded.const (v := v) (t := t) 1).indicator A
  have : 1 - δ ≤ b.arch (fun s => 1 - g s / r) := by
    rw [mean_sub, mean_div_const, b.const, sub_le_sub_iff_left, div_le_iff₀ hr]
    exact hg
  refine this.trans <| b.mono ((SampleLogBounded.const 1).sub (lg.div_const _)) l fun s => ?_
  by_cases h : g s < r
  · rw [Set.indicator_of_mem (show s ∈ A from h)]
    exact sub_le_self _ (div_nonneg (ng _) hr.le)
  · rw [Set.indicator_of_notMem (show s ∉ A from h), sub_nonpos]
    exact (one_le_div hr).mpr (not_lt.mp h)

-- As in CAT.UL.diagonal; ordinary rather than ultra filter.
private lemma slow {P : ℕ → ℝ → Prop} (h : ∀ n, ∀ᶠ t in 𝓝[>] 0, P n t) :
    ∃ d : ℝ → ℕ, Tendsto d (𝓝[>] 0) atTop ∧ ∀ᶠ t in 𝓝[>] 0, P (d t) t := by
  classical
  have hl : Tendsto (fun t : ℝ => ⌊t⁻¹⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  refine ⟨fun t => Nat.findGreatest (fun n => P n t) ⌊t⁻¹⌋₊,
    tendsto_atTop.2 fun n => ?_, ?_⟩
  · filter_upwards [hl.eventually (eventually_ge_atTop n), h n] with t ht hp
    exact Nat.le_findGreatest ht hp
  · filter_upwards [h 0] with t hp
    exact Nat.findGreatest_spec (P := fun n => P n t) (Nat.zero_le _) hp

theorem jointConcentration [Countable κ] (hf : ∀ k, Soft v p (f k)) : JointConcentration v p f := by
  obtain ⟨A, hA⟩ := exists_seq_tendsto (atTop : Filter (Finset κ))
  obtain ⟨r, _, hr, hr'⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  obtain ⟨d, hd, hp⟩ := slow fun n => total hf (A n) (mul_pos (hr n).1 (hr n).1)
  refine ⟨fun t => {s | ∑ k ∈ A (d t), min 1 |f k t s| < r (d t)}, ?_, ?_⟩
  · intro δ hδ
    filter_upwards [hp, (hr'.comp hd).eventually (gt_mem_nhds hδ)] with t ht lt μ hμ b
    apply le_trans (sub_le_sub_left lt.le _)
    refine markov b ?_ ?_ (hr (d t)).1 (ht μ hμ b)
    · refine LogBoundedOn.sum _ fun k _ => SampleLogBounded.bdd 1 fun s => ?_
      rw [abs_of_nonneg (by positivity)]
      exact min_le_left _ _
    · intro s
      exact Finset.sum_nonneg fun k _ => by positivity
  · intro k δ hδ
    filter_upwards [(hA.comp hd).eventually (eventually_finset_mem_atTop k),
      (hr'.comp hd).eventually (gt_mem_nhds hδ)] with t hk lt s hs
    have h : min 1 |f k t s| < r (d t) :=
      lt_of_le_of_lt (Finset.single_le_sum
        (f := fun k => min 1 |f k t s|) (fun _ _ => by positivity) hk) hs
    exact ((min_lt_iff.mp h).resolve_left (hr _).2.asymm).trans lt

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width
