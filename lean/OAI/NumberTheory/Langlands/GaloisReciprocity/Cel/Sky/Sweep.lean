module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Wide
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Dip
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Final sweep. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {D : Ports C}
  {E : (TimeGroup K → ℝ) → ℝ≥0∞}

private lemma countable_place (D : Ports C) : Countable D.Place := by
  apply Set.countable_univ_iff.mp
  exact (Set.countable_iUnion fun p => (D.above p).countable_toSet).mono fun v _ =>
    Set.mem_iUnion.mpr ⟨D.p v, (D.mem ..).mpr rfl⟩

private def N (e : Amp) (n : ℕ) : ℕ+ := ⟨⌊n / e.val⌋₊ + 1, Nat.succ_pos _⟩

private lemma N_lo (e : Amp) (n : ℕ) :
    (n : ℝ) ≤ (N e n).val * e.val := by
  apply (div_le_iff₀ e.pos).mp
  simpa [N] using (Nat.lt_floor_add_one (n / e.val)).le

private lemma N_atTop (e : Amp) :
    Tendsto (fun n => ((N e n).val : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => (div_le_iff₀ e.pos).mpr (N_lo e n))
    (tendsto_natCast_atTop_atTop.atTop_div_const e.pos)

private lemma N_mul_le (e : Amp) (n i : ℕ) (hi : i < (N e n).val) :
    i * e.val ≤ n :=
  (le_div_iff₀ e.pos).mp ((Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans
    (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) e.pos.le)))

private lemma N_ratio (e : Amp) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun n => (N e n).val * e.val / (n+2*R)) atTop (𝓝 1) := by
  have pos (n : ℕ) : 0 < n+2*R := by positivity
  have t : Tendsto (fun n : ℕ => n+2*R) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by positivity)) tendsto_natCast_atTop_atTop
  have v (x : ℝ) : Tendsto (fun n : ℕ => (n+x)/(n+2*R)) atTop (𝓝 1) := by
    rw [← add_zero (1 : ℝ)]
    refine (tendsto_const_nhds.add ((tendsto_const_nhds (x := x-2*R)).div_atTop t)).congr fun n => ?_
    field_simp [(pos n).ne']
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (v 0) (v e.val)
    (fun n => div_le_div_of_nonneg_right (by rw [add_zero]; exact N_lo e n) (pos n).le)
    (fun n => div_le_div_of_nonneg_right ?_ (pos n).le)
  simpa [N, add_mul] using
    add_le_add_left (N_mul_le e n _ (Nat.lt_succ_self ⌊n / e.val⌋₊)) e.val

private lemma dance_average
    (S : Finset D.Place) (m : ∀ v, ProbabilityMeasure (Tape (D.e v) K))
    (F G : Profile K) (J : Finset ℕ+) (n : ℕ) (R : ℝ) (hR : 0 < R)
    (hf : ∀ v ∈ S, radius (F-G) + (D.e v).val ≤ R)
    (hg : ∀ v ∈ S, radius (G-F) + (D.e v).val ≤ R)
    (h : ∀ s, Allow E F.profile G.profile
      (∑ v ∈ S, D.wt v * dance (m v) (N (D.e v) n) (F-G) (G-F) J s)) :
    Allow E F.profile G.profile
      (∑ v ∈ S, D.wt v * ((N (D.e v) n).val * (D.e v).val / (n+2*R) *
        fare (D.e v) J (reel (m v) (N (D.e v) n)) (F-G) (G-F))) := by
  let f v s := D.wt v * dance (m v) (N (D.e v) n) (F-G) (G-F) J s
  have hi (v) (_ : v ∈ S) : Integrable (f v) (volume.restrict (Set.Icc (-R) (n+R))) :=
    dance_int.const_mul _
  have eq : n + R - -R = n + 2*R := by ring
  have pos : 0 < n+2*R := by positivity
  obtain ⟨s, -, hs⟩ := exists_setAverage_le
    (by rw [Real.volume_Icc, eq]; exact (ENNReal.ofReal_pos.mpr pos).ne')
    (by simp) (integrable_finsetSum S hi)
  apply (h s).mono
  refine le_of_eq_of_le ?_ hs
  rw [setAverage_eq, Measure.real, Real.volume_Icc, eq, ENNReal.toReal_ofReal pos.le,
    smul_eq_mul, integral_finsetSum S hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  unfold f
  rw [integral_const_mul, integral_dance (hf v hv) (hg v hv) (N_mul_le _ _)]
  ring

lemma Slope.wide (h : Slope l D E) (hE : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.IsEnergy E) :
    ∃ p, Wide l D E p := by
  obtain ⟨m,span,allow⟩ := h
  have := countable_place D
  obtain ⟨p,φ,hφ,hp⟩ := CompactSpace.tendsto_subseq
    (fun n v => reel (m v) (N (D.e v) n))
  replace hp := tendsto_pi_nhds.mp hp
  refine ⟨p, fun v => plays_reel (N := fun n => N (D.e v) (φ n)) (span v)
    ((N_atTop _).comp hφ.tendsto_atTop) (hp v), ?_⟩
  intro F G rf rg S J
  obtain ⟨R,hR,hf,hg⟩ : ∃ R : ℝ, 0 < R ∧
      (∀ v ∈ S, radius (F-G)+(D.e v).val ≤ R) ∧
      (∀ v ∈ S, radius (G-F)+(D.e v).val ≤ R) := by
    obtain ⟨M,hM⟩ := (S.image fun v => (D.e v).val).exists_le
    have hm v (hv : v ∈ S) := hM _ (Finset.mem_image_of_mem _ hv)
    exact ⟨max 1 (max (radius (F-G)+M) (radius (G-F)+M)), by positivity,
      fun v hv => le_max_of_le_right (le_max_of_le_left (add_le_add le_rfl (hm v hv))),
      fun v hv => le_max_of_le_right (le_max_of_le_right (add_le_add le_rfl (hm v hv)))⟩
  let b v i := (N (D.e v) (φ i)).val * (D.e v).val / (φ i+2*R) *
    fare (D.e v) J (reel (m v) (N (D.e v) (φ i))) (F-G) (G-F)
  have bt (v) : Tendsto (b v) atTop (𝓝 (fare (D.e v) J (p v) (F-G) (G-F))) := by
    rw [← one_mul (fare ..)]
    exact ((N_ratio _ _ hR).comp hφ.tendsto_atTop).mul
      (fare_limit (hp v) (fun _ i => reel_marginal (span v) _ i) J)
  refine le_of_tendsto' (tendsto_const_nhds.add
    (ENNReal.tendsto_ofReal (tendsto_finsetSum S (fun v _ => (bt v).const_mul (D.wt v))))) fun i =>
      dance_average S m F G J (φ i) R hR hf hg (fun s => wing_allow hE (s := s) ?_)
  choose I hI using fun v => dance_le (m v) (N (D.e v) (φ i)) F G J s
  exact (allow _ _ (wing_reads rf s) (wing_reads rg s) S I).mono
    (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hI v) (D.nonneg v))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
