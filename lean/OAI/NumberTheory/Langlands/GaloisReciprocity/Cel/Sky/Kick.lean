module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Chord
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Reel

/-! Sweep the central legs. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {e : Amp} {m : ProbabilityMeasure (Tape e K)}
  {U V : Profile K} {i : ℤ} {j : ℕ+} {μ : Measure ℝ} [IsFiniteMeasure μ]

def foot (U V : Profile K) (i : ℤ) (j : ℕ+) (s : ℝ) (t : Tape e K) :=
  chord (step e j) U V (pairMap j (scroll i t)) (tick e i t.1.val - s)

def kick (m : ProbabilityMeasure (Tape e K)) (U V : Profile K) (i : ℤ) (j : ℕ+) (s : ℝ) :=
  e.val * (coef e j * ∫ t, foot U V i j s t ∂m.toMeasure)

def march (m : ProbabilityMeasure (Tape e K)) (N : ℕ+) (U V : Profile K) (j : ℕ+) (s : ℝ) :=
  ∑ i ∈ Finset.range N, kick m U V i j s

def dance (m : ProbabilityMeasure (Tape e K)) (N : ℕ+) (U V : Profile K)
    (J : Finset ℕ+) (s : ℝ) :=
  ∑ j ∈ J, (march m N U V j s + march m N V U j s)

lemma foot_int : Integrable (Function.uncurry (foot U V i j)) (μ.prod m.toMeasure) :=
  (chord_BM.comp (p := fun p : ℝ × Tape e K =>
    (pairMap j (scroll i p.2), tick e i p.2.1.val - p.1))
      (by apply Continuous.measurable; unfold tick; fun_prop)).integrable _

lemma kick_int : Integrable (kick m U V i j) μ :=
  (foot_int.integral_prod_left.const_mul _).const_mul _

variable {N : ℕ+} {J : Finset ℕ+} {R T : ℝ}

lemma march_int : Integrable (march m N U V j) μ :=
  integrable_finsetSum _ fun _ _ => kick_int

lemma dance_int : Integrable (dance m N U V J) μ :=
  integrable_finsetSum _ fun _ _ => march_int.add march_int

lemma integral_foot {i : ℕ} (t : Tape e K)
    (hu : radius U + e.val ≤ R) (hi : i * e.val ≤ T) :
    ∫ s in Set.Icc (-R) (T+R), foot U V i j s t =
      tone (step e j) U V (pairMap j (scroll i t)) := by
  unfold foot
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_left_eq_self]; rfl
  intro s hs
  by_contra hne
  have hx := abs_le.mp (bound_chord hne).1
  rw [tick, Int.cast_natCast] at hx
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) e.pos.le
  exact hs ⟨by linarith [t.1.property.1, e.pos], by linarith [t.1.property.2]⟩

lemma integral_kick {i : ℕ} (hu : radius U + e.val ≤ R) (hi : i * e.val ≤ T) :
    ∫ s in Set.Icc (-R) (T+R), kick m U V i j s = e.val *
      (coef e j * ∫ t, tone (step e j) U V (pairMap j (scroll i t)) ∂m.toMeasure) := by
  unfold kick
  rw [integral_const_mul, integral_const_mul, integral_integral_swap foot_int]
  congr 2
  exact integral_congr_ae (.of_forall fun t => integral_foot t hu hi)

lemma integral_march (hu : radius U + e.val ≤ R)
    (hN : ∀ i : ℕ, i < N.val → i * e.val ≤ T) :
    ∫ s in Set.Icc (-R) (T+R), march m N U V j s =
      (N.val * e.val) * echo e j (reel m N) U V := by
  unfold march echo
  rw [integral_finsetSum _ (fun _ _ => kick_int),
    reel_integral (fun μ _ => tone_integrable (pairMap_cont j).measurable μ)]
  rw [Finset.sum_congr rfl (fun i hi => integral_kick hu (hN i (Finset.mem_range.mp hi))),
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hp : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.pos
  field_simp

lemma integral_dance (hu : radius U + e.val ≤ R) (hv : radius V + e.val ≤ R)
    (hN : ∀ i : ℕ, i < N.val → i * e.val ≤ T) :
    ∫ s in Set.Icc (-R) (T+R), dance m N U V J s =
      (N.val * e.val) * fare e J (reel m N) U V := by
  unfold dance fare
  rw [integral_finsetSum (f := fun j s => march m N U V j s + march m N V U j s) _
    (fun _ _ => march_int.add march_int), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_add march_int march_int, integral_march hu hN, integral_march hv hN, mul_add]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
