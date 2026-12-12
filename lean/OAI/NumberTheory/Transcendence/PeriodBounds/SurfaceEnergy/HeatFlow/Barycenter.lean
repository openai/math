module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Barycenters for CAT(0)

Metric preliminaries for *Arithmetic estimates*, §C.1. Integrable random points
(without imposing a second moment). We take differences of squared costs,
so the variance argument applies without truncation. Jensen by the epigraph
method mentioned there. See the draft, including references to Sturm and to
Eells–Fuglede's idea of using the epigraph. Builds on the `Schanuel.CAT` library.
Related prior finite-index constructions/minima include
`OAI/Computability/VPVNP/Barycenter`; see also
`OAI/Geometry/HyperbolicGroups/CATZeroFurther`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter MeasureTheory
open scoped unitInterval Topology

variable {X Y Ω : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace Ω]

public structure IsL1 (μ : Measure Ω) (f : Ω → X) : Prop where
  meas : AEStronglyMeasurable f μ
  int (x : X) : Integrable (fun w => dist (f w) x) μ

section Costs

variable {μ : Measure Ω} {f g : Ω → X}

public theorem IsL1.of_int [IsFiniteMeasure μ] (hf : AEStronglyMeasurable f μ) (x : X)
    (hx : Integrable (fun w => dist (f w) x) μ) : IsL1 μ f where
  meas := hf
  int y := (hx.add (integrable_const (dist x y))).mono (hf.dist aestronglyMeasurable_const)
    (ae_of_all μ fun w => by
      rw [Real.norm_of_nonneg dist_nonneg]
      exact le_trans (dist_triangle _ _ _) (le_abs_self _))

public theorem IsL1.const [IsFiniteMeasure μ] (x : X) : IsL1 μ (fun _ => x) :=
  ⟨aestronglyMeasurable_const, fun _ => integrable_const _⟩

public theorem IsL1.real {f : Ω → ℝ} [IsFiniteMeasure μ] (hf : Integrable f μ) : IsL1 μ f :=
  .of_int hf.aestronglyMeasurable 0 (by simpa using hf.norm)

public theorem IsL1.dist_int [IsProbabilityMeasure μ] (hf : IsL1 μ f) (hg : IsL1 μ g) :
    Integrable (fun w => dist (f w) (g w)) μ := by
  let x := f (nonempty_of_isProbabilityMeasure μ).some
  exact ((hf.int x).add (hg.int x)).mono (hf.meas.dist hg.meas) (ae_of_all μ fun w => by
    rw [Real.norm_of_nonneg dist_nonneg]
    exact le_trans (dist_triangle_right _ _ _) (le_abs_self _))

private def dif (x y z : X) : ℝ := dist z y ^ 2 - dist z x ^ 2

private def changeBy (μ : Measure Ω) (f : Ω → X) (x y : X) : ℝ :=
  ∫ w, dif x y (f w) ∂μ

private lemma dif_est (x y z : X) :
    |dif x y z - dist x y ^ 2| ≤ (2 * dist x y) * dist z x := by
  unfold dif
  have h : |dist x y - dist z x| ≤ dist z y := by
    rw [dist_comm x y, dist_comm z y]
    exact abs_dist_sub_le _ _ _
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  apply abs_le.mpr
  constructor
  · linarith only [h']
  · linarith only [pow_le_pow_left₀ dist_nonneg (dist_triangle z x y) 2]

private lemma IsL1.dif_int [IsFiniteMeasure μ] (hf : IsL1 μ f) (x y : X) :
    Integrable (fun w => dif x y (f w)) μ := by
  have hc : Continuous (dif x y) := by unfold dif; fun_prop
  refine ((integrable_const (dist x y ^ 2)).add ((hf.int x).const_mul (2 * dist x y))).mono
    (hc.comp_aestronglyMeasurable hf.meas) (ae_of_all μ fun w => ?_)
  apply le_trans _ (le_abs_self _)
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply]
  constructor <;> linarith [sq_nonneg (dist x y), (abs_le.mp (dif_est x y (f w))).1, (abs_le.mp (dif_est x y (f w))).2]

variable [IsProbabilityMeasure μ]

private lemma IsL1.change_sub (hf : IsL1 μ f) (x y z : X) :
    changeBy μ f x z - changeBy μ f x y = changeBy μ f y z := by
  unfold changeBy
  rw [← integral_sub (hf.dif_int x z) (hf.dif_int x y)]
  refine integral_congr_ae (ae_of_all μ fun _ => ?_)
  simp only [dif]
  ring

private lemma IsL1.change_est (hf : IsL1 μ f) (x y : X) :
    |changeBy μ f x y - dist x y ^ 2| ≤ (2 * dist x y) * ∫ w, dist (f w) x ∂μ := by
  rw [← integral_const_mul]
  have hi := hf.dif_int x y
  have hs : changeBy μ f x y - dist x y ^ 2 =
      ∫ w, dif x y (f w) - dist x y ^ 2 ∂μ := by
    simp [changeBy, integral_sub hi (integrable_const _)]
  rw [hs, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (hi.sub (integrable_const _)).norm ((hf.int x).const_mul _) (fun w => dif_est ..))

private lemma IsL1.cont (hf : IsL1 μ f) (x : X) : Continuous (changeBy μ f x) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have h : Tendsto (fun z => changeBy μ f y z - dist y z ^ 2) (𝓝 y) (𝓝 0) := by
    refine squeeze_zero_norm (fun z => hf.change_est y z) ?_
    have h : Continuous (fun z => (2 * dist y z) * ∫ w, dist (f w) y ∂μ) := by fun_prop
    simpa using h.tendsto y
  have H := h.add ((tendsto_const_nhds (x := y)).dist tendsto_id |>.pow 2)
  simp at H
  unfold ContinuousAt
  simpa [← hf.change_sub x y] using H.add_const (changeBy μ f x y)

private lemma IsL1.quad [Space X] (hf : IsL1 μ f) (x : X) :
    Quad Set.univ (changeBy μ f x) := by
  intro a _ b _ t
  let p := 1 - (t : ℝ)
  let c := p * t * dist a b ^ 2
  have ia := (hf.dif_int x a).const_mul p
  have ib := (hf.dif_int x b).const_mul (t : ℝ)
  calc
    _ ≤ ∫ w, p * dif x a (f w) + t * dif x b (f w) - c ∂μ := by
      refine integral_mono (hf.dif_int _ _) ((ia.add ib).sub (integrable_const _)) ?_
      intro w
      simp only [dif, c, p]
      linear_combination cn a b t (f w)
    _ = _ := by
      have iab := ia.add ib
      rw [Pi.add_def] at iab
      rw [integral_sub iab (integrable_const c), integral_add ia ib,
        integral_const_mul, integral_const_mul]
      simp [changeBy, c, p]

private lemma IsL1.bdd (hf : IsL1 μ f) (x : X) :
    BddBelow (changeBy μ f x '' Set.univ) := by
  let d := ∫ w, dist (f w) x ∂μ
  refine ⟨- d ^ 2, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  have h := (abs_le.mp (hf.change_est x y)).1
  dsimp [d]
  linarith only [h, sq_nonneg (dist x y - ∫ w, dist (f w) x ∂μ)]

end Costs

/-- Barycenter for a probability law, meaningful for `IsL1`.
See `IsL1.variance` and `IsL1.eq_bary` for its characterization. -/
public def bary (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → X) : X := by
  classical
  exact if h : ∃ x, ∀ y, dist x y ^ 2 ≤ changeBy μ f x y then h.choose
    else f (nonempty_of_isProbabilityMeasure μ).some

section Bary

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → X} [Space X] [CompleteSpace X]

private lemma IsL1.variance_aux (hf : IsL1 μ f) :
    ∀ y, dist (bary μ f) y ^ 2 ≤ changeBy μ f (bary μ f) y := by
  unfold bary
  split
  · rename_i h; exact h.choose_spec
  · rename_i h
    exfalso
    let x := f (nonempty_of_isProbabilityMeasure μ).some
    obtain ⟨a, ha, hm⟩ := (hf.quad x).exists_min Geoconvex.univ
      isClosed_univ.isComplete ⟨x, Set.mem_univ _⟩ (hf.bdd x)
      (fun _ => isClosed_univ.inter (isClosed_le (hf.cont x) continuous_const))
    refine h ⟨a, fun y => ?_⟩
    rw [← hf.change_sub x]
    linarith only [(hf.quad x).variance Geoconvex.univ ha hm (Set.mem_univ y)]

public theorem IsL1.variance (hf : IsL1 μ f) (y : X) :
    dist (bary μ f) y ^ 2 ≤ ∫ w, dist (f w) y ^ 2 - dist (f w) (bary μ f) ^ 2 ∂μ :=
  hf.variance_aux y

public theorem IsL1.eq_bary (hf : IsL1 μ f) {x : X}
    (hx : ∀ y, 0 ≤ ∫ w, dist (f w) y ^ 2 - dist (f w) x ^ 2 ∂μ) :
    x = bary μ f := by
  have p : 0 ≤ changeBy μ f x (bary μ f) := hx _
  have e : changeBy μ f x x = 0 := by simp [changeBy, dif]
  have q := hf.variance_aux x
  rw [← hf.change_sub x, e] at q
  by_contra h
  linarith only [p, q, pow_pos (dist_pos.mpr (Ne.symm h)) 2]

public theorem IsL1.dist_bary (hf : IsL1 μ f) (hg : IsL1 μ g) :
    dist (bary μ f) (bary μ g) ≤ ∫ w, dist (f w) (g w) ∂μ := by
  let x := bary μ f
  let y := bary μ g
  change dist x y ≤ _
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h | h
  · rw [← h]; exact integral_nonneg (fun _ => dist_nonneg)
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two h)
  rw [← integral_const_mul]
  calc
    _ ≤ changeBy μ f x y + changeBy μ g y x := by
      have i : dist x y ^ 2 ≤ _ := hf.variance_aux y
      have j : dist y x ^ 2 ≤ _ := hg.variance_aux x
      rw [dist_comm] at j
      linear_combination i + j
    _ ≤ _ := by
      have i := hf.dif_int x y
      have j := hg.dif_int y x
      unfold changeBy
      rw [← integral_add i j]
      refine integral_mono (i.add j) ((hf.dist_int hg).const_mul _) (fun w => ?_)
      simp only [dif]
      have h := cross_le (f w) (g w) x y
      unfold cross at h
      linarith only [h]

public theorem bary_const (μ : Measure Ω) [IsProbabilityMeasure μ] (x : X) :
    bary μ (fun _ => x) = x :=
  ((IsL1.const x).eq_bary (fun _ => by simp)).symm

public theorem IsL1.bary_mem (hf : IsL1 μ f)
    {s : Set X} (hc : IsClosed s) (hv : Geoconvex s) (hs : ∀ᵐ w ∂μ, f w ∈ s) :
    bary μ f ∈ s := by
  obtain ⟨w, hw⟩ := hs.exists
  have p := hv.projects hc.isComplete ⟨f w, hw⟩ (bary μ f)
  have e : bary μ f = project s (bary μ f) := by
    have h := hf.variance (project s (bary μ f))
    have h' := h.trans (integral_nonpos_of_ae (hs.mono fun w hw => by
      have i := p.sq_le hw
      rw [dist_comm _ (f w), dist_comm _ (f w)] at i
      simp only [Pi.zero_apply]
      linarith only [i, sq_nonneg (dist (bary μ f) (project s (bary μ f)))]))
    by_contra ne
    exact (pow_pos (dist_pos.mpr ne) 2).not_ge h'
  rw [e]
  exact p.mem

end Bary

section Real

public instance : Space ℝ where
  segment a b t := by
    refine ⟨(1 - (t : ℝ)) * a + t * b, fun _ => le_of_eq ?_⟩
    simp only [Real.dist_eq, sq_abs]
    ring

public theorem real_chord (a b : ℝ) (t : I) :
    chord a b t = (1 - (t : ℝ)) * a + t * b := by
  symm
  apply eq_chord
  · simp only [Real.dist_eq]
    rw [← abs_of_nonneg (unitInterval.nonneg t), ← abs_mul, abs_of_nonneg (unitInterval.nonneg t),
      ← abs_neg ((t : ℝ) * _)]
    exact le_of_eq (by congr 1; ring)
  · simp only [Real.dist_eq]
    rw [← abs_of_nonneg (unitInterval.one_minus_nonneg t), ← abs_mul,
      abs_of_nonneg (unitInterval.one_minus_nonneg t)]
    exact le_of_eq (by congr 1; ring)

public theorem real_bary {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) : bary μ f = ∫ w, f w ∂μ := by
  symm
  apply (IsL1.real hf).eq_bary
  intro y
  set x := ∫ w, f w ∂μ
  simp only [Real.dist_eq, sq_abs]
  simp_rw [show ∀ w, (f w - y)^2 - (f w - x)^2 =
    (y^2 - x^2) + (2*(x-y)) * f w from fun w => by ring]
  rw [integral_add (integrable_const _) (hf.const_mul _), integral_const_mul]
  simp [← show x = ∫ w, f w ∂μ from rfl]
  linarith only [sq_nonneg (x-y)]

end Real

section Prod

local notation "P" => WithLp 2 (X × Y)

public theorem prod_dist_sq (a b : P) :
    dist a b ^ 2 = dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

variable [Space X] [Space Y]

public instance : Space P where
  segment a b t := by
    refine ⟨WithLp.toLp 2 (chord a.fst b.fst t, chord a.snd b.snd t), fun z => ?_⟩
    simp [prod_dist_sq]
    linear_combination cn a.fst b.fst t z.fst + cn a.snd b.snd t z.snd

public theorem prod_chord (a b : P) (t : I) :
    chord a b t = WithLp.toLp 2 (chord a.fst b.fst t, chord a.snd b.snd t) := by
  symm
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg (unitInterval.nonneg t) dist_nonneg)
    rw [prod_dist_sq, mul_pow, prod_dist_sq]
    simp
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (unitInterval.one_minus_nonneg t) dist_nonneg)
    rw [prod_dist_sq, mul_pow, prod_dist_sq]
    simp
    exact le_of_eq (by ring)

variable {μ : Measure Ω} {f : Ω → X} {g : Ω → Y}

omit [Space X] [Space Y] in
public theorem IsL1.prod (hf : IsL1 μ f) (hg : IsL1 μ g) :
    IsL1 μ (fun w => WithLp.toLp 2 (f w, g w)) := by
  have h := (WithLp.prod_continuous_toLp 2 X Y).comp_aestronglyMeasurable
    (hf.meas.prodMk hg.meas)
  refine ⟨h, fun z => ((hf.int z.fst).add (hg.int z.snd)).mono
    (h.dist aestronglyMeasurable_const) (ae_of_all μ fun w => ?_)⟩
  rw [Real.norm_of_nonneg dist_nonneg]
  refine le_trans ?_ (le_abs_self _)
  simp only [Pi.add_apply]
  apply le_of_sq_le_sq _ (by positivity)
  rw [prod_dist_sq]
  simp
  nlinarith [mul_nonneg (dist_nonneg (x := f w) (y := z.fst)) (dist_nonneg (x := g w) (y := z.snd))]

variable [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure μ]

public theorem IsL1.prod_bary (hf : IsL1 μ f) (hg : IsL1 μ g) :
    bary μ (fun w => WithLp.toLp 2 (f w, g w)) = WithLp.toLp 2 (bary μ f, bary μ g) := by
  symm
  apply (hf.prod hg).eq_bary
  intro z
  calc
    0 ≤ changeBy μ f (bary μ f) z.fst + changeBy μ g (bary μ g) z.snd :=
      add_nonneg ((sq_nonneg _).trans (hf.variance_aux z.fst))
        ((sq_nonneg _).trans (hg.variance_aux z.snd))
    _ = _ := by
      unfold changeBy
      rw [← integral_add (hf.dif_int _ _) (hg.dif_int _ _)]
      refine integral_congr_ae (ae_of_all μ fun w => ?_)
      simp [dif, prod_dist_sq]
      ring

public theorem IsL1.bary_rel (hf : IsL1 μ f) (hg : IsL1 μ g)
    (R : X → Y → Prop) (hc : IsClosed {p : X × Y | R p.1 p.2})
    (hv : ∀ ⦃x y x' y'⦄, R x y → R x' y' → ∀ t, R (chord x x' t) (chord y y' t))
    (hs : ∀ᵐ w ∂μ, R (f w) (g w)) : R (bary μ f) (bary μ g) := by
  have v : Geoconvex {p : P | R p.fst p.snd} := by
    intro p hp q hq t
    rw [prod_chord]
    exact hv (show R p.fst p.snd from hp) (show R q.fst q.snd from hq) t
  have h := (hf.prod hg).bary_mem (hc.preimage (WithLp.homeomorphProd 2 X Y).continuous) v hs
  rw [hf.prod_bary hg] at h
  exact h

end Prod

section Extra

variable {μ : Measure Ω} {f : Ω → X}

public theorem IsL1.diff_integrable [IsFiniteMeasure μ] (hf : IsL1 μ f) (x y : X) :
    Integrable (fun w => dist (f w) y ^ 2 - dist (f w) x ^ 2) μ :=
  hf.dif_int x y

public theorem IsL1.map [IsProbabilityMeasure μ] (hf : IsL1 μ f)
    {g : X → Y} {c : NNReal} (hg : LipschitzWith c g) : IsL1 μ (g ∘ f) := by
  let x := f (nonempty_of_isProbabilityMeasure μ).some
  have h := hg.continuous.comp_aestronglyMeasurable hf.meas
  refine .of_int h (g x) (((hf.int x).const_mul (c : ℝ)).mono (h.dist aestronglyMeasurable_const)
    (ae_of_all μ fun w => ?_))
  rw [Real.norm_of_nonneg dist_nonneg]
  exact le_trans (hg.dist_le_mul _ _) (le_abs_self _)

variable {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} {p : Λ → Ω}

public theorem IsL1.comp (hf : IsL1 μ f) (hp : MeasurePreserving p ν μ) :
    IsL1 ν (f ∘ p) :=
  ⟨hf.meas.comp_measurePreserving hp, fun x => hp.integrable_comp_of_integrable (hf.int x)⟩

variable [Space X] [CompleteSpace X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

public theorem IsL1.bary_comp (hf : IsL1 μ f) (hp : MeasurePreserving p ν μ) :
    bary ν (f ∘ p) = bary μ f := by
  symm
  apply (hf.comp hp).eq_bary
  intro y
  have e := integral_map hp.measurable.aemeasurable
    (f := fun w => dist (f w) y ^ 2 - dist (f w) (bary μ f) ^ 2)
    (by rw [hp.map_eq]; exact (hf.diff_integrable _ _).1)
  rw [hp.map_eq] at e
  exact ((sq_nonneg _).trans (hf.variance y)).trans (le_of_eq e)

public theorem IsL1.isometry_bary [Space Y] [CompleteSpace Y]
    (hf : IsL1 μ f) {g : X → Y} (hg : Isometry g) :
    g (bary μ f) = bary μ (g ∘ f) := by
  refine hf.bary_rel (hf.map hg.lipschitzWith) (fun x y => g x = y)
    (isClosed_eq (hg.continuous.comp continuous_fst) continuous_snd) ?_
    (ae_of_all μ fun _ => rfl)
  rintro x _ y _ rfl rfl t
  exact hg.map_chord ..

/-- Use with `R x t` expressing that the cost of `x` is at most `t`. -/
public theorem IsL1.jensen (hf : IsL1 μ f) {c : Ω → ℝ} (hc : Integrable c μ)
    (R : X → ℝ → Prop) (hR : IsClosed {p : X × ℝ | R p.1 p.2})
    (hv : ∀ ⦃x y x' y'⦄, R x y → R x' y' → ∀ t : I,
      R (chord x x' t) ((1 - (t : ℝ)) * y + t * y'))
    (hs : ∀ᵐ w ∂μ, R (f w) (c w)) :
    R (bary μ f) (∫ w, c w ∂μ) := by
  rw [← real_bary hc]
  exact hf.bary_rel (.real hc) R hR
    (fun _ _ _ _ h h' t => by rw [real_chord]; exact hv h h' t) hs

end Extra

section Finite

variable {K : Type*}

private def uniform (K : Type*) [MeasurableSpace K] : Measure K :=
  (Nat.card K : ENNReal)⁻¹ • Measure.count

local instance [MeasurableSpace K] [Finite K] [Nonempty K] :
    IsProbabilityMeasure (uniform K) where
  measure_univ := by
    let := Fintype.ofFinite K
    simp [uniform, Measure.count_univ, ENNReal.inv_mul_cancel, Fintype.card_ne_zero]

private theorem uniform_L1 [MeasurableSpace K] [MeasurableSingletonClass K] [Finite K]
    [Nonempty K] (f : K → X) : IsL1 (uniform K) f :=
  ⟨.of_discrete, fun _ => .of_finite⟩

open scoped BigOperators

private theorem uniform_integral [MeasurableSpace K] [MeasurableSingletonClass K]
    [Fintype K] (f : K → ℝ) :
    ∫ k, f k ∂uniform K = Finset.univ.expect f := by
  simp [uniform, integral_smul_measure, Finset.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]

/-- Uniform barycenter. -/
public def av [Finite K] [Nonempty K] (f : K → X) : X :=
  letI : MeasurableSpace K := ⊤
  bary (uniform K) f

variable [Nonempty K] [Space X] [CompleteSpace X]

public theorem av_variance [Fintype K] (f : K → X) (x : X) :
    dist (av f) x ^ 2 ≤ Finset.univ.expect (fun k => dist (f k) x ^ 2 - dist (f k) (av f) ^ 2) := by
  let : MeasurableSpace K := ⊤
  rw [← uniform_integral]
  exact (uniform_L1 f).variance x

public theorem eq_av [Fintype K] {f : K → X} {x : X}
    (hx : ∀ y, 0 ≤ Finset.univ.expect (fun k => dist (f k) y ^ 2 - dist (f k) x ^ 2)) :
    x = av f := by
  let : MeasurableSpace K := ⊤
  exact (uniform_L1 f).eq_bary (fun y => by rw [uniform_integral]; exact hx y)

public theorem dist_av [Fintype K] (f g : K → X) :
    dist (av f) (av g) ≤ Finset.univ.expect (fun k => dist (f k) (g k)) := by
  let : MeasurableSpace K := ⊤
  rw [← uniform_integral]
  exact (uniform_L1 f).dist_bary (uniform_L1 g)

public theorem av_mem [Finite K] {f : K → X} {s : Set X}
    (hc : IsClosed s) (hv : Geoconvex s) (hs : ∀ k, f k ∈ s) : av f ∈ s := by
  let : MeasurableSpace K := ⊤
  exact (uniform_L1 f).bary_mem hc hv (ae_of_all _ hs)

public theorem av_const [Finite K] (x : X) : av (fun _ : K => x) = x := by
  let : MeasurableSpace K := ⊤
  exact bary_const (uniform K) x

public theorem real_av [Fintype K] (f : K → ℝ) : av f = Finset.univ.expect f := by
  let : MeasurableSpace K := ⊤
  rw [← uniform_integral]
  exact real_bary .of_finite

public theorem av_equiv [Finite K] {L : Type*} [Finite L] [Nonempty L]
    (e : L ≃ K) (f : K → X) : av (fun l => f (e l)) = av f := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite L
  symm
  apply eq_av
  intro y
  have h := (sq_nonneg _).trans (av_variance f y)
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ] at h ⊢
  rw [e.sum_comp (fun k => dist (f k) y ^ 2 - dist (f k) (av f) ^ 2), Fintype.card_congr e]
  exact h

variable [Space Y] [CompleteSpace Y]

public theorem av_rel [Finite K] {f : K → X} {g : K → Y} (R : X → Y → Prop)
    (hc : IsClosed {p : X × Y | R p.1 p.2})
    (hv : ∀ ⦃x y x' y'⦄, R x y → R x' y' → ∀ t, R (chord x x' t) (chord y y' t))
    (hs : ∀ k, R (f k) (g k)) : R (av f) (av g) := by
  let : MeasurableSpace K := ⊤
  exact (uniform_L1 f).bary_rel (uniform_L1 g) R hc hv (ae_of_all _ hs)

public theorem isometry_av [Finite K] {g : X → Y} (hg : Isometry g) (f : K → X) :
    g (av f) = av (fun k => g (f k)) := by
  let : MeasurableSpace K := ⊤
  exact (uniform_L1 f).isometry_bary hg

public theorem prod_av [Finite K] (f : K → X) (g : K → Y) :
    av (fun k => WithLp.toLp 2 (f k, g k)) = WithLp.toLp 2 (av f, av g) := by
  let : MeasurableSpace K := ⊤
  exact (uniform_L1 f).prod_bary (uniform_L1 g)

end Finite

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
