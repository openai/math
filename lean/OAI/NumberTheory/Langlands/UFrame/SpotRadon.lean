module

public import OAI.NumberTheory.Langlands.UFrame.SpotMean
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Radon limits from spots

Suppose we read off a point of a compact Hausdorff space at each spot.
Then we have a Radon measure representing means: integrals are prescribed
for any continuous real test whose values at spots are given by a tame
field. If such tests separate points and every point occurs, we have
full support.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

open MeasureTheory Filter
open scoped Topology

variable {I : Type*} {U : UFrame I}
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
variable {X : Type*} (q : U.Spot μ → X)

variable [TopologicalSpace X]

/-- A continuous test and a tame field for it. -/
structure SpotTest (f : X → ℝ) (g : ∀ i, Ω i → ℝ) : Prop where
  continuous : Continuous f
  tame : U.Tame μ g
  tends (w : U.Spot μ) : Tendsto (fun z => g z.1 z.2) w.f (𝓝 (f (q w)))

namespace SpotTest

theorem const (c : ℝ) : SpotTest q (fun _ => c) (fun _ _ => c) :=
  ⟨continuous_const, .const _, fun _ => tendsto_const_nhds⟩

variable {q} {f f' : X → ℝ} {g g' : ∀ i, Ω i → ℝ}

theorem eval (h : SpotTest q f g) (w : U.Spot μ) : w.eval g = f (q w) :=
  w.eval_eq (h.tends w)

theorem add (h : SpotTest q f g) (k : SpotTest q f' g') :
    SpotTest q (fun x => f x + f' x) (fun i y => g i y + g' i y) :=
  ⟨h.continuous.add k.continuous, h.tame.add k.tame, fun w => (h.tends w).add (k.tends w)⟩

theorem mul (h : SpotTest q f g) (k : SpotTest q f' g') :
    SpotTest q (fun x => f x * f' x) (fun i y => g i y * g' i y) :=
  ⟨h.continuous.mul k.continuous, h.tame.mul k.tame, fun w => (h.tends w).mul (k.tends w)⟩

theorem comp (h : SpotTest q f g) {t : ℝ → ℝ} (ht : Continuous t) :
    SpotTest q (fun x => t (f x)) (fun i y => t (g i y)) :=
  ⟨ht.comp h.continuous, h.tame.comp ht, fun w => ht.continuousAt.tendsto.comp (h.tends w)⟩

theorem comp_pi {J : Type*} [Finite J] {a : J → X → ℝ} {b : J → ∀ i, Ω i → ℝ}
    (h : ∀ j, SpotTest q (a j) (b j)) {t : (J → ℝ) → ℝ} (ht : Continuous t) :
    SpotTest q (fun x => t (fun j => a j x)) (fun i y => t (fun j => b j i y)) where
  continuous := ht.comp (continuous_pi fun j => (h j).continuous)
  tame := (Tame.pi (fun i y j => b j i y) fun j => (h j).tame).comp ht
  tends w := ht.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun j => (h j).tends w)

theorem mean_eq (h : SpotTest q f g) (k : SpotTest q f g') (hm : U.Thick μ) :
    U.mean μ g = U.mean μ g' := by
  have hk (w) := (h.eval w).trans (k.eval w).symm
  exact le_antisymm (h.tame.mean_mono k.tame hm fun w => (hk w).le)
    (k.tame.mean_mono h.tame hm fun w => (hk w).ge)

end SpotTest

variable [MeasurableSpace X]

def RepresentsSpots (ν : Measure X) : Prop :=
  ∀ ⦃f g⦄, SpotTest q f g → Tendsto (fun i => ∫ y, g i y ∂μ i) U.f (𝓝 (∫ x, f x ∂ν))

open scoped CompactlySupported in
omit [MeasurableSpace X] in
private theorem positive_ext [CompactSpace X] (hm : U.Thick μ) :
    ∃ L : C_c(X, ℝ) →ₚ[ℝ] ℝ, ∀ (f : C_c(X, ℝ)) g, SpotTest q f g →
      L f = U.mean μ g := by
  let D : Submodule ℝ C_c(X, ℝ) :=
    { carrier := {f | ∃ g, SpotTest q f g}
      zero_mem' := ⟨_, .const q 0⟩
      add_mem' := by rintro _ _ ⟨g,h⟩ ⟨g',k⟩; exact ⟨_,h.add k⟩
      smul_mem' := by rintro c _ ⟨g,h⟩; exact ⟨_,(SpotTest.const q c).mul h⟩ }
  have : ∀ f : D, ∃ g, SpotTest q f.val g := fun f => f.property
  choose g hg using this
  let p : C_c(X, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨D, {
      toFun := fun f => U.mean μ (g f)
      map_add' a b := ((hg (a+b)).mean_eq ((hg a).add (hg b)) hm).trans
        ((hg a).tame.mean_add (hg b).tame hm)
      map_smul' c a := ((hg (c • a)).mean_eq ((SpotTest.const q c).mul (hg a)) hm).trans
        ((hg a).tame.mean_smul hm c)
    }⟩
  have : PosSMulMono ℝ C_c(X, ℝ) := ⟨fun _ ha _ _ h x => mul_le_mul_of_nonneg_left (h x) ha⟩
  have pos (f : D) (hf : 0 ≤ f.val) : 0 ≤ p f := by
    apply (hg f).tame.mean_nonneg hm
    intro w
    rw [(hg f).eval]
    exact hf _
  have dense (y : C_c(X, ℝ)) : ∃ f : D, 0 ≤ f.val + y := by
    obtain ⟨b,h⟩ := (isCompact_range y.continuous).bddBelow
    let f : C_c(X, ℝ) := ⟨ContinuousMap.const X (-b), .of_compactSpace _⟩
    have hf : f ∈ D := ⟨_, .const q (-b)⟩
    refine ⟨⟨f,hf⟩, fun x => ?_⟩
    change 0 ≤ -b + y x
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (h ⟨x,rfl⟩)
  obtain ⟨L,test,hn⟩ := riesz_extension (PointedCone.positive ℝ _) p pos dense
  have hL : Monotone L := by
    intro a b hab
    rw [← sub_nonneg, ← map_sub]
    exact hn _ (sub_nonneg.mpr hab)
  refine ⟨⟨L,hL⟩, fun f b h => ?_⟩
  have hf : f ∈ D := ⟨b,h⟩
  exact (test ⟨f,hf⟩).trans ((hg ⟨f,hf⟩).mean_eq h hm)

theorem exists_representsSpots [T2Space X] [CompactSpace X] [BorelSpace X]
    (hm : U.Thick μ) :
    ∃ ν : Measure X, ν.Regular ∧ IsFiniteMeasure ν ∧ RepresentsSpots q ν := by
  obtain ⟨L,hL⟩ := positive_ext q hm
  refine ⟨RealRMK.rieszMeasure L, inferInstance, inferInstance, fun f g h => ?_⟩
  let F : CompactlySupportedContinuousMap X ℝ :=
    ⟨⟨f,h.continuous⟩, .of_compactSpace _⟩
  have eq : (∫ x, f x ∂RealRMK.rieszMeasure L) = U.mean μ g :=
    (RealRMK.integral_rieszMeasure L F).trans (hL F g h)
  rw [eq]
  exact h.tame.tendsto_mean hm

theorem tail_eventually_lt {g : ∀ i, Ω i → ℝ} (hm : U.Thick μ)
    (hi : ∀ᶠ i in U.f, Integrable (g i) (μ i))
    (hn : ∀ᶠ i in U.f, 0 ≤ᵐ[μ i] g i)
    (h : Tendsto (fun i => ∫ x, g i x ∂μ i) U.f (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in U.tail μ, g z.1 z.2 < ε := by
  have hreal : Tendsto (fun i => (μ i).real {x | ε ≤ g i x}) U.f (𝓝 0) := by
    have h' := h.div_const ε
    rw [zero_div] at h'
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h'
    filter_upwards [hi, hn] with i hi hn
    exact (le_div_iff₀' hε).mpr (mul_meas_ge_le_integral_of_nonneg hn hi ε)
  have hh := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at hh
  rw [eventually_tail]
  simp only [not_lt]
  refine hh.congr' ?_
  filter_upwards [hm.finite] with i hi
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

omit [MeasurableSpace X] in
theorem SpotTest.cutoff
    (sep : ∀ x y : X, x ≠ y → ∃ f g, SpotTest q f g ∧ f x ≠ f y)
    (x : X) {K : Set X} (hc : IsCompact K) (hx : x ∉ K) :
    ∃ f g, SpotTest q f g ∧ 0 < f x ∧ ∀ y ∈ K, f y = 0 := by
  refine hc.induction_on ?_ ?_ ?_ ?_
  · exact ⟨_,_, .const q 1, zero_lt_one, by simp⟩
  · rintro _ _ h ⟨_,_, hf, a, b⟩
    exact ⟨_,_, hf, a, fun y hy => b y (h hy)⟩
  · rintro _ _ ⟨_,_, hf, a, b⟩ ⟨_,_, hf', a', b'⟩
    refine ⟨_,_, hf.mul hf', mul_pos a a', ?_⟩
    rintro y (hy | hy)
    · rw [b y hy, zero_mul]
    · rw [b' y hy, mul_zero]
  · intro y hy
    obtain ⟨f,g,h,ne⟩ := sep x y (by rintro rfl; exact hx hy)
    obtain ⟨ε,hε,lt⟩ := exists_between (dist_pos.mpr ne)
    have c : Continuous fun t => max (dist t (f y) - ε) 0 :=
      ((continuous_id'.dist continuous_const).sub continuous_const).max continuous_const
    refine ⟨_, nhdsWithin_le_nhds (h.continuous.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds (f y) hε)), _,_, h.comp c, ?_, ?_⟩
    · exact (sub_pos.mpr lt).trans_le (le_max_left _ _)
    · exact fun _ hz => max_eq_right (sub_nonpos.mpr hz)

variable {q} {ν : Measure X}

namespace RepresentsSpots

theorem openPos [CompactSpace X] (r : RepresentsSpots q ν) (hm : U.Thick μ)
    (surj : Function.Surjective q)
    (sep : ∀ x y : X, x ≠ y → ∃ f g, SpotTest q f g ∧ f x ≠ f y) :
    ν.IsOpenPosMeasure where
  open_pos W hW hn e := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨w,rfl⟩ := surj x
    obtain ⟨f,g,h,pos,z⟩ := SpotTest.cutoff q sep (q w) hW.isClosed_compl.isCompact
      (fun h => h hx)
    have hz : (∫ x, |f x| ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      have : ∀ᵐ x ∂ν, x ∉ W := ae_iff.mpr (by simpa)
      filter_upwards [this] with x hx
      exact abs_eq_zero.mpr (z x hx)
    obtain ⟨ε,hε,hlt⟩ := exists_between pos
    have k := h.comp continuous_abs
    have lim := r k
    rw [hz] at lim
    have hs := tail_eventually_lt hm (k.tame.integrable hm)
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => abs_nonneg _) lim hε
    have le : f (q w) ≤ ε :=
      le_of_tendsto (h.tends w) ((hs.filter_mono w.le_tail).mono fun _ h => (le_abs_self _).trans h.le)
    exact hlt.not_ge le

theorem tends_mass (r : RepresentsSpots q ν) :
    Tendsto (fun i => (μ i).real Set.univ) U.f (𝓝 (ν.real Set.univ)) := by
  simpa only [integral_const, smul_eq_mul, mul_one] using r (.const q 1)

theorem prob (r : RepresentsSpots q ν) [IsFiniteMeasure ν] [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure ν := by
  have h : ν.real Set.univ = 1 := by
    refine tendsto_nhds_unique r.tends_mass ?_
    simp
  constructor
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ), ← measureReal_def, h, ENNReal.ofReal_one]

end RepresentsSpots

end OAI.NumberTheory.Langlands.UFrame
