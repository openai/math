module

public import OAI.NumberTheory.Langlands.PrimePhaseSpace

/-!
# Unfolding the phase legs

The legs displaced by counts of Frobenius steps, retaining either the
vertical or horizontal absolute phase, parameterize time-group point ×
phase. We give the measure-preserving joint maps, leg sum formula, and
elementary leg index bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory TimeGroup Multiplicative Set
open scoped ENNReal

variable {G : Type*} [Group G]
variable (p : Nat.Primes) (φ : G)

section Index

/-- Only finitely many legs can reach a fixed compact pitch range. -/
theorem finite_phaseLeg (a b : ℝ) :
    {n | ∃ z : PhasePair G p, (phaseLeg φ n z).1.toAdd ∈ Icc a b}.Finite := by
  let l := logPrime p
  apply (finite_Icc ⌈(a - l) / l⌉ ⌊(b + l) / l⌋).subset
  rintro n ⟨z, h⟩
  rw [phaseLeg_time, mem_Icc] at h
  have hl : 0 < l := logPrime_pos p
  constructor
  · rw [Int.ceil_le, div_le_iff₀ hl]
    dsimp [l]
    linarith only [h.1, z.1.property.2, z.2.property.1]
  · rw [Int.le_floor, le_div_iff₀ hl]
    dsimp [l]
    linarith only [h.2, z.1.property.1, z.2.property.2]

/-- At most one leg in a short pitch interval. -/
theorem phaseLeg_unique (z : PhasePair G p) {a b : ℝ} (h : b - a < logPrime p)
    {m n} (hm : (phaseLeg φ m z).1.toAdd ∈ Icc a b)
    (hn : (phaseLeg φ n z).1.toAdd ∈ Icc a b) : m = n := by
  rw [phaseLeg_time, mem_Icc] at hm hn
  have h₁ : (m : ℝ) < n + 1 := by
    apply (mul_lt_mul_iff_left₀ (logPrime_pos p)).mp
    linarith only [hm.2, hn.1, h]
  have h₂ : (n : ℝ) < m + 1 := by
    apply (mul_lt_mul_iff_left₀ (logPrime_pos p)).mp
    linarith only [hn.2, hm.1, h]
  norm_cast at h₁ h₂
  omega

end Index

/-- Lay out translates of the phase domain. -/
def phaseSpread (y : ℤ × Phase G p) : TimeGroup G :=
  y.2.val * phaseStep p φ ^ y.1

private theorem spread_unique (x : TimeGroup G) :
    ∃! n : ℤ, x * (phaseStep p φ ^ n)⁻¹ ∈ phaseSet G p := by
  simpa [phaseSet, phaseStep, sub_eq_add_neg, zsmul_eq_mul] using
    existsUnique_sub_zsmul_mem_Ico (logPrime_pos p) x.1.toAdd 0

theorem phaseSpread_bijective : Function.Bijective (phaseSpread p φ) := by
  constructor
  · rintro ⟨m,w⟩ ⟨n,v⟩ h
    have : m = n := by
      apply (spread_unique p φ (phaseSpread p φ (m,w))).unique
      · simp [phaseSpread]
      · rw [h]
        simp [phaseSpread]
    subst n
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel h))
  · intro x
    obtain ⟨n, hn, -⟩ := spread_unique p φ x
    exact ⟨(n, ⟨_, hn⟩), by simp [phaseSpread]⟩

/-- Joint unfolding map, keeping horizontal (`false`) or vertical (`true`) phase. -/
def phaseRun (i : Bool) (y : ℤ × PhasePair G p) : TimeGroup G × Phase G p :=
  (phaseLeg φ y.1 y.2, if i then y.2.2 else y.2.1)

theorem phaseRun_false (y : ℤ × PhasePair G p) :
    phaseRun p φ false y = Prod.map Inv.inv id (phaseRun p φ true (-y.1, y.2.swap)) := by
  simp [phaseRun, phaseLeg_swap]

theorem phaseRun_bijective (i : Bool) : Function.Bijective (phaseRun p φ i) := by
  have v : Function.Bijective (phaseRun p φ true) := by
    constructor
    · rintro ⟨m,x,y⟩ ⟨n,u,z⟩ h
      have : y = z := congrArg Prod.snd h
      subst z
      have e : (m,x) = (n,u) :=
        (phaseSpread_bijective p φ).injective (mul_right_cancel (congrArg Prod.fst h))
      cases e; rfl
    · rintro ⟨w,y⟩
      obtain ⟨⟨m,x⟩, e⟩ := (phaseSpread_bijective p φ).surjective (w * y.val)
      exact ⟨(m,x,y), Prod.ext (by change phaseSpread p φ (m,x) * _ = _; rw [e]; simp) rfl⟩
  cases i
  · rw [funext (phaseRun_false p φ)]
    exact (inv_bijective.prodMap Function.bijective_id).comp
      (v.comp (neg_bijective.prodMap Prod.swap_bijective))
  · exact v

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

theorem measurePreserving_phaseSpread :
    MeasurePreserving (phaseSpread p φ) (Measure.count.prod (phaseMeasure G p)) (kappa G) := by
  have hm : Measurable (phaseSpread p φ) := by unfold phaseSpread; fun_prop
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), lintegral_count]
  let f (n : ℤ) := S ∩ (fun x => x * (phaseStep p φ ^ n)⁻¹) ⁻¹' phaseSet G p
  have hf n : MeasurableSet (f n) := hS.inter
    ((measurable_id.mul_const _) (measurableSet_phaseSet G p))
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro m n ne
    exact disjoint_left.mpr fun {x} hx hy =>
      ne ((spread_unique p φ x).unique hx.2 hy.2)
  have hu : ⋃ n, f n = S := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun x hx => ?_
    obtain ⟨n,hn,-⟩ := spread_unique p φ x
    exact mem_iUnion.mpr ⟨n,hx,hn⟩
  refine Eq.trans ?_ ((measure_iUnion (μ := kappa G) hd hf).symm.trans (congrArg _ hu))
  apply tsum_congr
  intro n
  rw [phaseMeasure, (MeasurableEmbedding.subtype_coe (measurableSet_phaseSet G p)).comap_apply,
    ← (measurePreserving_mul_right (kappa G) (phaseStep p φ ^ n)).measure_preimage
      (hf n).nullMeasurableSet]
  congr 1
  ext x
  change (∃ y : Phase G p, y.val * phaseStep p φ ^ n ∈ S ∧ y.val = x) ↔
    x * phaseStep p φ ^ n ∈ S ∧
      x * phaseStep p φ ^ n * (phaseStep p φ ^ n)⁻¹ ∈ phaseSet G p
  rw [mul_inv_cancel_right]
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨hy,y.2⟩, fun h => ⟨⟨_,h.2⟩,h.1,rfl⟩⟩

open Measure in
theorem measurePreserving_phaseRun (i : Bool) :
    MeasurePreserving (phaseRun p φ i)
      (Measure.count.prod (legMeasure G p)) ((kappa G).prod (phaseMeasure G p)) := by
  have v : MeasurePreserving (phaseRun p φ true)
      (Measure.count.prod (legMeasure G p)) ((kappa G).prod (phaseMeasure G p)) := by
    let g (y : Phase G p) (x : ℤ × Phase G p) := phaseSpread p φ x * y.val⁻¹
    have hm : Measurable (Function.uncurry g) := by
      change Measurable (fun z : Phase G p × (ℤ × Phase G p) =>
        phaseSpread p φ z.2 * z.1.val⁻¹)
      unfold phaseSpread; fun_prop
    have h (y : Phase G p) :
        MeasurePreserving (g y) (Measure.count.prod (phaseMeasure G p)) (kappa G) :=
      (measurePreserving_mul_right _ _).comp (measurePreserving_phaseSpread p φ)
    exact measurePreserving_swap.comp <|
      ((MeasurePreserving.id (phaseMeasure G p)).skew_product hm
        (Filter.Eventually.of_forall fun y => (h y).map_eq)).comp <|
        measurePreserving_swap.comp <| (measurePreserving_prodAssoc _ _ _).symm _
  cases i
  · rw [funext (phaseRun_false p φ)]
    exact ((measurePreserving_inv _).prod (MeasurePreserving.id _)).comp <|
      v.comp ((measurePreserving_neg _).prod measurePreserving_swap)
  · exact v

theorem embedding_phaseRun [T2Space G] (i : Bool) :
    MeasurableEmbedding (phaseRun p φ i) := by
  let := TopologicalSpace.metrizableSpaceMetric G
  let := (measurableSet_phaseSet G p).standardBorel
  exact (measurePreserving_phaseRun p φ i).measurable.measurableEmbedding
    (phaseRun_bijective p φ i).injective

theorem sum_map_phaseLeg :
    Measure.sum (fun n => (legMeasure G p).map (phaseLeg φ n)) =
      ENNReal.ofReal (logPrime p) • kappa G := by
  have h := measurePreserving_phaseRun p φ true
  rw [← phaseMeasure_univ G p, ←Measure.map_fst_prod, ←h.map_eq,
    Measure.map_map measurable_fst h.measurable]
  have hm := measurable_fst.comp h.measurable
  ext S hS
  rw [Measure.sum_apply _ hS, Measure.map_apply hm hS, Measure.prod_apply (hm hS), lintegral_count]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (continuous_phaseLeg φ n).measurable hS]
  rfl

theorem map_phaseLeg_le (n : ℤ) :
    (legMeasure G p).map (phaseLeg φ n) ≤ ENNReal.ofReal (logPrime p) • kappa G := by
  rw [← sum_map_phaseLeg p φ]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.sum_apply _ hS]
  exact ENNReal.le_tsum (f := fun i => (legMeasure G p).map (phaseLeg φ i) S) n

theorem quasiMeasurePreserving_phaseLeg (n : ℤ) :
    Measure.QuasiMeasurePreserving (phaseLeg φ n) (legMeasure G p) (kappa G) := by
  refine ⟨(continuous_phaseLeg φ n).measurable, ?_⟩
  intro S hS
  exact le_zero_iff.mp ((map_phaseLeg_le p φ n S).trans (by simp [hS]))

theorem lintegral_phaseRun {f : TimeGroup G × Phase G p → ℝ≥0∞}
    (hf : AEMeasurable f ((kappa G).prod (phaseMeasure G p))) (i : Bool) :
    (∫⁻ z, ∑' n, f (phaseRun p φ i (n,z)) ∂(legMeasure G p)) =
      ∫⁻ y, f y ∂((kappa G).prod (phaseMeasure G p)) := by
  have h := measurePreserving_phaseRun p φ i
  rw [← h.map_eq, lintegral_map' (by rwa [h.map_eq]) h.measurable.aemeasurable,
    lintegral_prod_symm (μ := Measure.count)]
  · simp only [lintegral_count]
  · exact hf.comp_quasiMeasurePreserving h.quasiMeasurePreserving

theorem integral_phaseRun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : TimeGroup G × Phase G p → E}
    (hf : Integrable f ((kappa G).prod (phaseMeasure G p))) (i : Bool) :
    (∫ z, ∑' n, f (phaseRun p φ i (n,z)) ∂(legMeasure G p)) =
      ∫ y, f y ∂((kappa G).prod (phaseMeasure G p)) := by
  have h := measurePreserving_phaseRun p φ i
  have hf' : Integrable (fun x => f (phaseRun p φ i x)) _ :=
    (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (by rw [h.map_eq]; exact hf.aestronglyMeasurable),
    integral_prod_symm _ hf']
  refine integral_congr_ae (hf'.prod_left_ae.mono fun z hz => ?_)
  simpa [Measure.real] using (integral_countable hz).symm

end OAI.NumberTheory.Langlands
