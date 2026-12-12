module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Uniqueness for complex moments with discrete spectrum

For summable complex `b`, positive moments determine the sums of coefficients
in each nonzero fiber of `b`. We use this to project moment identities
coefficientwise despite discontinuity of the projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Moment

open Filter Topology

variable {ι : Type*}

/-- Detect unit fiber. Eliminate finitely many large bases by differences,
then use dominated convergence (cf. Mathlib's L-series injectivity argument). -/
lemma detect_one_aux {a b : ι → ℂ}
    (h : ∀ n : ℕ, HasSum (fun i => a i * b i ^ n) 0)
    (s : Finset ℂ) (hne : 1 ∉ s)
    (hs : ∀ i, a i ≠ 0 → b i ≠ 1 → 1 ≤ ‖b i‖ → b i ∈ s) :
    ∑' i : b ⁻¹' {1}, a i = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have hs' i (ha : a i ≠ 0) (hb : b i ≠ 1) : ‖b i‖ < 1 := by
      exact lt_of_not_ge fun h => Finset.notMem_empty _ (hs i ha hb h)
    have ha : Summable a := by simpa using (h 0).summable
    refine tendsto_nhds_unique (f := fun n : ℕ => ∑' i, a i * b i ^ n) (l := atTop) ?_ ?_
    · rw [tsum_subtype]
      refine tendsto_tsum_of_dominated_convergence ha.norm (fun i => ?_) (.of_forall fun n i => ?_)
      · by_cases hb : b i = 1
        · simp [hb]
        simp [hb]
        by_cases ha : a i = 0
        · simp [ha]
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hs' i ha hb)).const_mul (a i)
      · by_cases ha : a i = 0
        · simp [ha]
        by_cases hb : b i = 1
        · simp [hb]
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hs' i ha hb).le)
    · simpa only [(h _).tsum_eq] using tendsto_const_nhds (x := (0 : ℂ))
  | @insert c s _ ih =>
    obtain ⟨hc, hne⟩ := not_or.mp (mt Finset.mem_insert.mpr hne)
    let a' i := a i * (b i - c)
    have hout : ∑' i : b ⁻¹' {1}, a' i = 0 := by
      refine ih (fun n => ?_) hne ?_
      · convert! (h (n + 1)).sub ((h n).mul_right c) using 1
        · funext i; dsimp [a']; ring
        · simp
      · intro i hi hb hi'
        obtain ⟨ha, hn⟩ := mul_ne_zero_iff.mp hi
        exact (Finset.mem_insert.mp (hs i ha hb hi')).resolve_left (sub_ne_zero.mp hn)
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hc)
    rw [← tsum_mul_right, ← hout]
    exact tsum_congr fun i => by dsimp [a']; rw [show b i = 1 from i.2]

lemma detect_one {a b : ι → ℂ} (hb : Summable b)
    (h : ∀ n : ℕ, HasSum (fun i => a i * b i ^ n) 0) :
    ∑' i : b ⁻¹' {1}, a i = 0 := by
  classical
  have hfin : Set.Finite {i | 1 ≤ ‖b i‖} := by
    simpa [Set.compl_ofPred] using mem_cofinite.mp (hb.tendsto_cofinite_zero.norm.eventually_lt_const
      (by simp : ‖(0 : ℂ)‖ < 1))
  exact detect_one_aux h ((hfin.image b).toFinset.erase 1) (Finset.notMem_erase _ _)
    (fun i _ h h' => Finset.mem_erase.mpr ⟨h, (Set.Finite.mem_toFinset _).mpr ⟨i, h', rfl⟩⟩)

def Rep (b a : ι → ℂ) (f : ℕ → ℂ) : Prop :=
  ∀ n, HasSum (fun i => a i * b i ^ (n + 1)) (f n)

/-- Positive moments zero implies coefficients sum to zero on each nonzero fiber. -/
lemma detect {a b : ι → ℂ} (hb : Summable b)
    (h : Rep b a 0) {c : ℂ} (hc : c ≠ 0) :
    ∑' i : b ⁻¹' {c}, a i = 0 := by
  let e i := b i / c
  have hf : e ⁻¹' {1} = b ⁻¹' {c} := by ext; simp [e, div_eq_one_iff_eq hc]
  have he : ∑' i : e ⁻¹' {1}, a i * e i = 0 := by
    refine detect_one (a := fun i => a i * e i) (hb.div_const c) (fun n => ?_)
    simpa only [mul_assoc, ← pow_succ', e, ← div_pow, mul_div_assoc,
      Pi.zero_apply, zero_div] using (h n).div_const (c ^ (n+1))
  rw [← hf, ← he]
  exact tsum_congr fun i => by rw [show e i = 1 from i.2, mul_one]

/-- Pair of sequences represented compatibly with projection on coefficients. -/
def Projects (P : ℂ →+ ℂ) (f g : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (b a : ι → ℂ), Summable b ∧ Rep b a f ∧ Rep b (P ∘ a) g

variable {P : ℂ →+ ℂ} {f g f' g' : ℕ → ℂ}

lemma Projects.eq_zero (h : Projects P f g) (hf : ∀ n, f n = 0) (n : ℕ) :
    g n = 0 := by
  obtain ⟨ι, b, a, hb, hf', hg⟩ := h
  rw [← ((hg n).tsum_fiberwise b).tsum_eq]
  convert! (tsum_zero (α := ℂ) (β := ℂ)) using 1
  refine tsum_congr fun c => ?_
  dsimp only [Function.comp_apply]
  simp_rw [show ∀ i : b ⁻¹' {c}, b i = c from fun i => i.2]
  rw [tsum_mul_right]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  apply mul_eq_zero_of_left
  have hfin : (b ⁻¹' {c}).Finite := by
    simpa [Set.preimage, Set.compl_ofPred] using mem_cofinite.mp
      (hb.tendsto_cofinite_zero.eventually (eventually_ne_nhds hc.symm))
  have := hfin.fintype
  rw [tsum_fintype, ← map_sum]
  rw [show f = 0 from funext hf] at hf'
  have := detect hb hf' hc
  rw [tsum_fintype] at this
  rw [this, map_zero]

lemma Projects.add (h : Projects P f g) (h' : Projects P f' g') :
    Projects P (fun n => f n + f' n) (fun n => g n + g' n) := by
  obtain ⟨ι, b, a, hb, hf, hg⟩ := h
  obtain ⟨ι', b', a', hb', hf', hg'⟩ := h'
  exact ⟨_, Sum.elim b b', Sum.elim a a', Summable.sum _ hb hb',
    fun n => HasSum.sum (hf n) (hf' n),
    fun n => HasSum.sum (hg n) (hg' n)⟩

lemma Projects.const (P : ℂ →+ ℂ) (x : ℂ) :
    Projects P (fun _ => x) (fun _ => P x) := by
  refine ⟨Unit, fun _ => 1, fun _ => x, (hasSum_fintype _).summable, fun n => ?_, fun n => ?_⟩
  · simp
  · simp

lemma Rep.mul {κ : Type*} {a b : ι → ℂ} {a' b' : κ → ℂ}
    (h : Rep b a f) (h' : Rep b' a' f') :
    Rep (fun i : ι × κ => b i.1 * b' i.2) (fun i => a i.1 * a' i.2)
      (fun n => f n * f' n) := by
  intro n
  convert! (h n).mul (h' n)
    ((h n).summable.norm.mul_norm (h' n).summable.norm).of_norm using 1
  funext i
  rw [mul_pow, mul_mul_mul_comm]

lemma Projects.mul {κ : Type} {a' b' : κ → ℂ}
    (h : Projects P f g) (hb' : Summable b') (h' : Rep b' a' f')
    (hm : ∀ x i, P (x * a' i) = P x * a' i) :
    Projects P (fun n => f n * f' n) (fun n => g n * f' n) := by
  obtain ⟨ι, b, a, hb, hf, hg⟩ := h
  refine ⟨_, _, _, (hb.norm.mul_norm hb'.norm).of_norm, hf.mul h', ?_⟩
  convert! hg.mul h' using 1
  funext i
  exact hm _ _

end OAI.NumberTheory.Transcendence.Moment
