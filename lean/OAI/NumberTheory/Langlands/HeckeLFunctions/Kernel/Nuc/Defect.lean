module

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # A joint formulation of the finite- and infinite-place absolute defect estimates

For a unitary representation π, write f = 1 - π.
Then ‖f(x)+f(y)-f(xy)‖₁ ≤ d(x)+d(y) where d(x) = Re Tr f(x).
We need to deduce ∫‖f‖₁ ≤ C ∫d (plus bounded tails at the archimedean place
resulting in an additive constant times dimension). Some properties of
measures making such a principle true.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

variable {G H : Type} [Monoid G] [TopologicalSpace G]
  [Monoid H] [TopologicalSpace H]

variable {E : Type} [NormedAddCommGroup E]

structure Defect (b : ℝ≥0) (f : G → E) (d : G → ℝ≥0) : Prop where
  cont : Continuous f
  measure : Continuous d
  one : f 1 = 0
  vanish : d 1 = 0
  bound (x) : ‖f x‖₊ ≤ b
  bound' (x) : d x ≤ b
  error (x y) : ‖f x + f y - f (x*y)‖₊ ≤ d x + d y

lemma Defect.comp {b} {f : G → E} {d} (h : Defect b f d)
    (p : H →* G) (hp : Continuous p) : Defect b (f ∘ p) (d ∘ p) :=
  ⟨h.cont.comp hp,h.measure.comp hp,by simp [h.one],by simp [h.vanish],
    fun _ => h.bound _,fun _ => h.bound' _,fun x y => by simpa using h.error (p x) (p y)⟩

variable [MeasurableSpace G] [MeasurableSpace H]

/-- Absolute defect criterion. -/
def Absorbs (μ : Measure G) (c : ℝ≥0∞) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b} {f : G → E} {d}, Defect b f d →
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ 5 * (∫⁻ x, (d x : ℝ≥0∞) ∂μ) + c * b

namespace Absorbs

variable {μ ν : Measure G} {c r : ℝ≥0∞}

lemma mono (h : Absorbs μ c) (hr : c ≤ r) : Absorbs μ r :=
  fun hD => (h hD).trans (by gcongr)

lemma univ (μ : Measure G) : Absorbs μ (μ Set.univ) := by
  intro E _ _ b f d h
  calc
    _ ≤ ∫⁻ _, (b : ℝ≥0∞) ∂μ := lintegral_mono fun x => ENNReal.coe_le_coe.mpr (h.bound x)
    _ ≤ _ := by rw [lintegral_const, mul_comm]; exact le_add_self

lemma add (h : Absorbs μ c) (k : Absorbs ν r) : Absorbs (μ + ν) (c+r) := by
  intro E _ _ b f d hD
  rw [lintegral_add_measure,lintegral_add_measure]
  refine (add_le_add (h hD) (k hD)).trans ?_
  rw [add_mul,mul_add,add_add_add_comm]

lemma smul (h : Absorbs μ c) (r : ℝ≥0∞) : Absorbs (r • μ) (r*c) := by
  intro E _ _ b f d hD
  rw [lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul,
    mul_left_comm (5:ℝ≥0∞), mul_assoc,← mul_add]
  exact mul_le_mul_right (h hD) _


variable [OpensMeasurableSpace G]

omit [OpensMeasurableSpace G] in
lemma congr (h : Absorbs μ c) (k : ∀ g : G → ℝ≥0∞, Continuous g → g 1 = 0 →
    ∫⁻ x, g x ∂ν = ∫⁻ x, g x ∂μ) : Absorbs ν c := by
  intro E _ _ b f d hD
  rw [k _ hD.cont.enorm (by simp [hD.one]),
    k _ (by have := hD.measure; fun_prop) (by simp [hD.vanish])]
  exact h hD

lemma push {ν : Measure H} (h : Absorbs ν c) (p : H →* G) (hp : Continuous p)
    (hm : Measurable p) : Absorbs (ν.map p) c := by
  intro E _ _ b f d hD
  rw [lintegral_map hD.cont.enorm.measurable hm,
    lintegral_map (by have := hD.measure.measurable; fun_prop) hm]
  exact h (hD.comp _ hp)

omit [OpensMeasurableSpace G] in
lemma mixture {X : Type*} [MeasurableSpace X] (ν : Measure X) (k : X → Measure G)
    (hk : ∀ g : G → ℝ≥0∞, Continuous g → g 1 = 0 →
      ∫⁻ z, g z ∂μ = ∫⁻ x, ∫⁻ z, g z ∂(k x) ∂ν)
    {e : X → ℝ≥0∞} (he : Measurable e)
    (h : ∀ x, Absorbs (k x) (e x)) :
    Absorbs μ (∫⁻ x, e x ∂ν) := by
  intro E _ _ b f d hD

  rw [hk _ hD.cont.enorm (by simp [hD.one]),
    hk _ (show Continuous (fun z => (d z : ℝ≥0∞)) by have := hD.measure; fun_prop)
      (by simp [hD.vanish]),
    ← lintegral_const_mul' _ _ (by simp), ← lintegral_mul_const _ he,
    ← lintegral_add_right _ (show Measurable (fun x => e x * b) from he.mul measurable_const)]
  exact lintegral_mono fun x => h x hD

/-- Haar invariant case; works also for a probability with an invariant
part of density at least 1/4. -/
lemma haar_like (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ᵐ x ∂μ, MeasurePreserving (fun y => x*y) ν ν)
    (hν : ν ≤ (4 : ℝ≥0∞) • μ) : Absorbs μ 0 := by
  intro E _ _ b f d hD
  have point : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ d x + ∫⁻ y, (d y : ℝ≥0∞) ∂ν := by
    filter_upwards [h] with x hx
    obtain ⟨L,hL,e⟩ := exists_dual_vector'' ℝ (f x)
    have cm := L.continuous.comp hD.cont
    have i : Integrable (fun y => L (f y)) ν := Integrable.of_bound cm.aestronglyMeasurable b
      (Eventually.of_forall fun y => (L.le_of_opNorm_le hL (f y)).trans (by
        simpa using (NNReal.coe_le_coe.mpr (hD.bound y))))
    have e' : L (f x) = ∫ y, L (f x + f y - f (x*y)) ∂ν := by
      simp only [map_add,map_sub]
      have im : Integrable (fun y => L (f y)) (ν.map fun y => x*y) := by rwa [hx.map_eq]
      have ia : Integrable (fun y => L (f x) + L (f y)) ν := (integrable_const _).add i
      have ib : Integrable (fun y => L (f (x*y))) ν := im.comp_measurable hx.measurable
      rw [integral_sub ia ib,
        integral_add (integrable_const _) i, ← integral_map hx.measurable.aemeasurable
         im.1, hx.map_eq]
      simp

    calc
      _ = ‖L (f x)‖ₑ := by simp [e]
      _ ≤ ∫⁻ y, ‖L (f x + f y - f (x*y))‖ₑ ∂ν := by
        rw [e']; exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, (d x : ℝ≥0∞) + d y ∂ν := lintegral_mono fun y => by
        dsimp
        rw [← ENNReal.coe_add, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ((L.le_of_opNorm_le hL _).trans ?_)
        rw [one_mul]; exact NNReal.coe_le_coe.mpr (hD.error x y)
      _ = _ := by rw [lintegral_add_left measurable_const]; simp
  have q := lintegral_mono_ae point
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at q
  rw [zero_mul,add_zero]
  have e := lintegral_mono' hν (le_refl (fun y => (d y : ℝ≥0∞)))
  rw [lintegral_smul_measure,smul_eq_mul] at e
  exact q.trans ((add_le_add le_rfl e).trans (by rw [show (5 : ℝ≥0∞) = 1+4 by norm_num,
    add_mul,one_mul]))

lemma invariant_prob (μ : Measure G) [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, MeasurePreserving (fun y => x*y) μ μ) : Absorbs μ 0 :=
  haar_like μ μ h (by
    conv_lhs => rw [← one_smul ℝ≥0∞ μ]
    gcongr; simp)


section Squaring

omit [OpensMeasurableSpace G]
variable [BorelSpace G] [ContinuousMul G]

/-- Absorption from a doubling map controlling the measure. Archimedean application. -/
lemma squaring (μ ν : Measure G)
    (hp : μ.map (fun x => x*x) ≤ (3/2 : ℝ≥0∞) • μ + ν)
    (hfin : ∀ U ∈ 𝓝 (1:G), μ Uᶜ < ⊤) :
    Absorbs μ (2 * ν Set.univ) := by
  intro E _ _ b f d h
  let t (c : ℝ) (x : G) := ENNReal.ofReal (‖f x‖ - c)
  have tm (c) : Measurable (t c) := (h.cont.norm.measurable.sub measurable_const).ennreal_ofReal
  have clip (c : ℝ) (hc : 0 < c) :
      ∫⁻ x, t c x ∂μ ≤ 5 * (∫⁻ x, (d x : ℝ≥0∞) ∂μ) + 2 * ν Set.univ * b := by
    let I := ∫⁻ x, t c x ∂μ
    have hb (x) : t c x ≤ b := by
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ((sub_le_self _ hc.le).trans ?_)
      exact NNReal.coe_le_coe.mpr (h.bound _)
    have ifin : I < ⊤ := by
      let U := {x | ‖f x‖ < c}
      have ho : IsOpen U := isOpen_lt h.cont.norm continuous_const

      calc
        _ ≤ ∫⁻ x, Uᶜ.indicator (fun _ => (b : ℝ≥0∞)) x ∂μ := lintegral_mono fun x => by
          by_cases hx : x ∈ U
          · simp [t,hx,(show ‖f x‖ < c from hx).le]
          · simpa [hx] using hb x
        _ < ⊤ := by
          rw [lintegral_indicator ho.measurableSet.compl,setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hfin U (ho.mem_nhds (by simpa [U,h.one])))
    have sq (x) : 2 * t c x ≤ t c (x*x) + 2 * d x := by
      dsimp [t]
      have e : ‖f x + f x - f (x*x)‖ ≤ (d x : ℝ) + d x := NNReal.coe_le_coe.mpr (h.error x x)
      have l := norm_add_le (f x + f x - f (x*x)) (f (x*x))
      rw [sub_add_cancel,← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        at l
      rw [two_smul] at l
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact (ENNReal.ofReal_le_ofReal (by linarith : 2 * (‖f x‖ - c) ≤
        ‖f (x*x)‖ - c + 2 * d x)).trans (ENNReal.ofReal_add_le)

    let D := ∫⁻ x, (d x : ℝ≥0∞) ∂μ
    have sm : Measurable (fun x : G => x*x) := (continuous_id.mul continuous_id).measurable
    have q : 2 * I ≤ 3/2 * I + b * ν Set.univ + 2 * D := by
      dsimp only [I,D]
      rw [← lintegral_const_mul _ (tm _)]
      refine (lintegral_mono sq).trans ?_
      rw [lintegral_add_left (show Measurable (fun x => t c (x*x)) from (tm c).comp sm),
        lintegral_const_mul' _ _ (by simp), ← lintegral_map (tm _) sm]
      apply add_le_add_left
      refine (lintegral_mono' hp (le_refl (t c))).trans ?_
      rw [lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,← lintegral_const]
      gcongr
      exact hb _
    replace q := mul_le_mul_right q 2
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc,show (2:ℝ≥0∞) * (3/2) = 3 by
      rw [mul_comm, ENNReal.div_mul_cancel]; all_goals norm_num] at q
    rw [show (2:ℝ≥0∞)*2 = 3+1 by norm_num,add_mul,one_mul,add_assoc] at q
    refine ((ENNReal.add_le_add_iff_left
      (ENNReal.mul_lt_top (by norm_num : (3:ℝ≥0∞) < ⊤) ifin).ne).mp q).trans ?_
    rw [add_comm,← mul_assoc,mul_comm (b : ℝ≥0∞),← mul_assoc]
    gcongr; norm_num

  obtain ⟨a,ha,hpos,hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have i (x) : ‖f x‖ₑ ≤ ⨆ n, t (a n) x := by
    have hh := ENNReal.tendsto_ofReal (tendsto_const_nhds (x := ‖f x‖) |>.sub hlim)
    rw [sub_zero, ofReal_norm] at hh
    exact le_of_tendsto' hh fun n => le_iSup (fun m => t (a m) x) n
  refine (lintegral_mono i).trans ?_
  rw [lintegral_iSup (f := fun n => t (a n)) (fun _ => tm _)]
  · exact iSup_le fun _ => clip _ (hpos _)
  · exact fun _ _ hij _ => ENNReal.ofReal_le_ofReal
      (sub_le_sub_left (ha.antitone hij) _)

end Squaring
end Absorbs


end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
