module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Kernel moments force covariance vanishing

Used for faith in the pose reconstruction. If an excess correlation is
positive semidefinite (its symmetric part), and the excess integrates all
powers of the coordinate inner product to zero, it vanishes on the diagonal
for all test functions.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

section Functional

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private def diagK (f : C(X, ℝ)) : C(X × X, ℝ) :=
  f.comp .fst * f.comp .snd

private lemma continuous_diagK : Continuous (diagK (X := X)) :=
  (ContinuousMap.compCLM ℝ ℝ .fst).continuous.mul (ContinuousMap.compCLM ℝ ℝ .snd).continuous

private lemma vanish_continuous
    (L : C(X × X, ℝ) →L[ℝ] ℝ)
    (pos : ∀ f, 0 ≤ L (diagK f))
    {ι : Type*} [Fintype ι] (c : ι → C(X, ℝ))
    (sep : ∀ x y : X, x ≠ y → ∃ i, c i x ≠ c i y)
    (mom : ∀ n : ℕ, L ((∑ i, diagK (c i)) ^ n) = 0)
    (f : C(X, ℝ)) :
    L (diagK f) = 0 := by
  let K := ∑ i, diagK (c i)
  let Q (n : ℕ) (g : C(X, ℝ)) := L (K ^ n * diagK g)
  have mul (n) (g : C(X, ℝ)) : Q (n+1) g = ∑ i, Q n (c i * g) := by
    unfold Q
    rw [pow_succ, mul_assoc, show K * diagK g = ∑ i, diagK (c i * g) by
      dsimp [K]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext; simp only [diagK, ContinuousMap.comp_apply, ContinuousMap.mul_apply]; ring,
      Finset.mul_sum, map_sum]
  have h0 (g) : Q 0 g = L (diagK g) := by simp [Q]
  have nn (n) (g) : 0 ≤ Q n g := by
    induction n generalizing g with
    | zero => rw [h0]; exact pos _
    | succ n ih => rw [mul]; exact Finset.sum_nonneg (fun _ _ => ih _)
  let Null (g) := ∀ n, Q n g = 0
  have nc : IsClosed {g | Null g} := by
    unfold Null
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq
      (L.continuous.comp (continuous_const.mul continuous_diagK)) continuous_const
  have n1 : Null 1 := by
    intro n
    unfold Q
    rw [show diagK (1 : C(X, ℝ)) = 1 by ext; simp [diagK], mul_one]
    exact mom n
  have na {x y} (hx : Null x) (hy : Null y) : Null (x+y) := by
    intro n
    suffices Q n (x+y) + Q n (x-y) = Q n x + Q n x + Q n y + Q n y by
      linarith only [this, hx n, hy n, nn n (x-y), nn n (x+y)]
    unfold Q
    simp only [← map_add]
    congr 1; ext
    simp only [diagK, ContinuousMap.comp_apply, ContinuousMap.mul_apply,
      ContinuousMap.add_apply, ContinuousMap.sub_apply]
    ring
  have ns (r : ℝ) {x} (hx : Null x) : Null (r • x) := by
    intro n
    unfold Q
    have e : K ^ n * diagK (r • x) = (r^2) • (K ^ n * diagK x) := by
      ext
      simp only [diagK, ContinuousMap.comp_apply, ContinuousMap.mul_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      ring
    rw [e, map_smul, show L _ = 0 from hx n, smul_zero]
  let A : Subalgebra ℝ C(X, ℝ) := {
    carrier := {x | ∀ y, Null y → Null (x * y)}
    add_mem' := by
      intro x y hx hy g hg
      rw [add_mul]
      exact na (hx g hg) (hy g hg)
    mul_mem' := by
      intro x y hx hy g hg
      rw [mul_assoc]
      exact hx _ (hy _ hg)
    algebraMap_mem' := by
      intro r g hg
      rw [← Algebra.smul_def]
      exact ns _ hg }
  have sp : A.SeparatesPoints := by
    intro x y h
    obtain ⟨i, hi⟩ := sep x y h
    refine ⟨_, ⟨c i, ?_, rfl⟩, hi⟩
    intro g hg n
    exact le_antisymm
      ((Finset.single_le_sum (f := fun j => Q n (c j * g)) (fun _ _ => nn _ _)
        (Finset.mem_univ i)).trans (by rw [← mul, hg]))
      (nn _ _)
  have hf : f ∈ A.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ sp]
    trivial
  have hs : (A : Set C(X, ℝ)) ⊆ {g | Null g} := by
    intro g hg; rw [← mul_one g]; exact hg 1 n1
  have hf' : Null f := closure_minimal hs nc hf
  exact (h0 f).symm.trans (hf' 0)

end Functional

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma ci {μ : Measure X} [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def obs (μ : Measure X) [IsFiniteMeasure μ] : C(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := fun f g => integral_add (ci f) (ci g)
    map_smul' := fun r f => integral_smul (μ := μ) r (f : X → ℝ) }
    (μ.real univ)
    (fun f => (norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)).trans
      (mul_comm ..).le)

variable (α β : Measure (X × X)) [IsFiniteMeasure α] [IsFiniteMeasure β]

private lemma pos_of_simple
    (h1 : α.map Prod.fst = β.map Prod.fst)
    (h2 : α.map Prod.snd = β.map Prod.snd)
    (h : ∀ f : SimpleFunc X ℝ, (∀ x, f x ∈ Icc 0 1) →
      (∫ p, f p.1 * f p.2 ∂β) ≤ ∫ p, f p.1 * f p.2 ∂α)
    (f : C(X, ℝ)) :
    0 ≤ (obs α - obs β) (diagK f) := by
  let L := obs α - obs β
  have nn (g : C(X, ℝ)) (hg : ∀ x, g x ∈ Icc 0 1) : 0 ≤ L (diagK g) := by
    have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    let s := SimpleFunc.approxOn g g.continuous.measurable (Icc 0 1) 0 hz
    have hs (n) (x) : s n x ∈ Icc 0 1 := SimpleFunc.approxOn_mem _ _ _ _
    have ht (x) : Tendsto (fun n => s n x) atTop (𝓝 (g x)) :=
      SimpleFunc.tendsto_approxOn _ _ (subset_closure (hg x))
    have hp (μ : Measure (X × X)) [IsFiniteMeasure μ] :
        Tendsto (fun n => ∫ p, s n p.1 * s n p.2 ∂μ) atTop (𝓝 (obs μ (diagK g))) := by
      refine tendsto_integral_of_dominated_convergence (μ := μ) (f := diagK g) (fun _ => 1)
        (fun n => Measurable.aestronglyMeasurable ?_) (integrable_const _)
        (fun n => .of_forall fun p => ?_)
        (.of_forall fun _ => (ht _).mul (ht _))
      · exact ((s n).measurable.comp measurable_fst).mul ((s n).measurable.comp measurable_snd)
      · rw [Real.norm_of_nonneg (mul_nonneg (hs n _).1 (hs n _).1)]
        exact (mul_le_of_le_one_left (hs n _).1 (hs n _).2).trans (hs n _).2
    exact sub_nonneg.mpr
      (le_of_tendsto_of_tendsto' (hp β) (hp α) fun n => h _ (hs n))
  have ls (p : C(X × X, X)) (hp : α.map p = β.map p) (g : C(X, ℝ)) :
      L (g.comp p) = 0 := by
    have hc (μ : Measure (X × X)) [IsFiniteMeasure μ] :
        (∫ x, g x ∂μ.map p) = obs μ (g.comp p) :=
      integral_map (μ := μ) p.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable
    rw [show L = obs α - obs β from rfl, sub_apply]
    exact sub_eq_zero.mpr (by rw [← hc, ← hc, hp])
  let r := ‖f‖ + 1
  let t := 2*r
  have ht : 0 < t := by unfold t r; positivity
  let g : C(X, ℝ) := ⟨fun x => (f x + r) / t, by fun_prop⟩
  have hg x : g x ∈ Icc 0 1 := by
    have hf := abs_le.mp (show |f x| ≤ ‖f‖ from f.norm_coe_le_norm x)
    change (f x + r)/t ∈ _
    exact ⟨div_nonneg (by unfold r; linarith) ht.le,
      (div_le_one ht).mpr (by unfold t r; linarith)⟩
  have eg : (t^2) • diagK g = diagK f + r • f.comp .fst +
      r • f.comp .snd + r^2 • (1 : C(X, ℝ)).comp .fst := by
    ext
    simp [diagK, g]
    field_simp
    ring
  have e := congrArg L eg
  simp only [map_add, map_smul, ls .fst h1, ls .snd h2, smul_zero, add_zero] at e
  exact e ▸ (mul_nonneg (sq_nonneg t) (nn g hg))

private lemma measure_eq_of_diag
    (h : ∀ f, (obs α - obs β) (diagK f) = 0) :
    α + α.map Prod.swap = β + β.map Prod.swap := by
  let xy (f g : C(X, ℝ)) := f.comp (.fst (β := X)) * g.comp .snd
  have hs (f g) : obs α (xy f g) + obs α (xy g f) =
      obs β (xy f g) + obs β (xy g f) := by
    have d : xy f g + xy g f = diagK (f+g) - diagK f - diagK g := by
      ext
      simp [xy, diagK]
      ring
    rw [← map_add, ← map_add, d]
    rw [← sub_eq_zero, ← sub_apply]
    simp only [map_sub, h, sub_zero]
  have ev (μ : Measure (X × X)) [IsFiniteMeasure μ] (f g) :
      obs (μ + μ.map Prod.swap) (xy f g) = obs μ (xy f g) + obs μ (xy g f) := by
    change (∫ p, xy f g p ∂(μ + μ.map Prod.swap)) = _
    rw [integral_add_measure (ci _) (ci _),
      integral_map measurable_swap.aemeasurable (xy f g).continuous.aestronglyMeasurable]
    have d : (fun p => xy f g (Prod.swap p)) = (xy g f : _ → ℝ) := funext fun _ => mul_comm ..
    rw [d]; rfl

  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro f g
  let b : C(X × X, ℝ) := xy ⟨_,f.continuous⟩ ⟨_,g.continuous⟩
  change obs (α + α.map Prod.swap) b = obs (β + β.map Prod.swap) b
  unfold b
  rw [ev, ev]
  exact hs _ _


/-- If powers of the kernel integrate equally and excess PSD on
simple functions, the two measures have identical diagonal-set masses. -/
public theorem diagonal_masses
    {ι : Type*} [Fintype ι] (c : ι → X → ℝ)
    (cont : ∀ i, Continuous (c i))
    (sep : ∀ x y : X, x ≠ y → ∃ i, c i x ≠ c i y)
    (h1 : α.map Prod.fst = β.map Prod.fst)
    (h2 : α.map Prod.snd = β.map Prod.snd)
    (pos : ∀ f : SimpleFunc X ℝ, (∀ x, f x ∈ Icc 0 1) →
      (∫ p, f p.1 * f p.2 ∂β) ≤ ∫ p, f p.1 * f p.2 ∂α)
    (mom : ∀ n : ℕ,
      (∫ p, (∑ i, c i p.1 * c i p.2) ^ n ∂α) = ∫ p, (∑ i, c i p.1 * c i p.2)^n ∂β)
    {s : Set X} (hs : MeasurableSet s) :
    α.real (s ×ˢ s) = β.real (s ×ˢ s) := by
  let c' : ι → C(X, ℝ) := fun i => ⟨_, cont i⟩
  have e : α + α.map Prod.swap = β + β.map Prod.swap := by
    refine measure_eq_of_diag α β (vanish_continuous _
      (pos_of_simple α β h1 h2 pos) c' sep ?_)
    intro n
    rw [sub_apply, sub_eq_zero]
    let f := (∑ i, diagK (c' i)) ^ n
    change (∫ p, f p ∂α) = ∫ p, f p ∂β
    simp [f, diagK, c', mom]
  have d := congrArg (fun μ => μ.real (s ×ˢ s)) e
  simp only [Measure.real, Measure.add_apply,
    Measure.map_apply measurable_swap (hs.prod hs), Set.preimage_swap_prod,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at d
  unfold Measure.real
  linarith

/-- Coupling version: if the inner-product law is the iid law, and
excess covariance is PSD on the diagonal, diagonal set masses are squares. -/
public theorem diagonal_masses_eq_sq
    (σ : Measure X) [IsProbabilityMeasure σ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (v : X → V) (cont : Continuous v) (inj : Function.Injective v)
    (h1 : α.map Prod.fst = σ)
    (h2 : α.map Prod.snd = σ)
    (law : α.map (fun p => inner ℂ (v p.1) (v p.2)) =
      (σ.prod σ).map (fun p => inner ℂ (v p.1) (v p.2)))
    (pos : ∀ f : SimpleFunc X ℝ, (∀ x, f x ∈ Icc 0 1) →
      (∫ x, f x ∂σ) ^ 2 ≤ ∫ p, f p.1 * f p.2 ∂α)
    {s : Set X} (hs : MeasurableSet s) :
    α.real (s ×ˢ s) = σ.real s ^ 2 := by
  let : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ _
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let b := stdOrthonormalBasis ℝ V
  let c i x := inner ℝ (b i) (v x)
  refine Eq.trans (diagonal_masses α (σ.prod σ) c (fun _ => continuous_const.inner cont)
    ?_ (by simpa [Measure.map_fst_prod] using h1) (by simpa [Measure.map_snd_prod] using h2)
    ?_ ?_ hs) (by simp [Measure.real, sq])
  · intro x y h
    by_contra! h'
    apply h
    apply inj
    apply b.repr.injective
    ext i
    simpa [c, b.repr_apply_apply] using h' i
  · intro f h
    rw [integral_prod_mul f f, ← sq]
    exact pos f h
  · intro n
    let k (p : X × X) := inner ℂ (v p.1) (v p.2)
    have hk : Continuous k := (cont.comp continuous_fst).inner (cont.comp continuous_snd)
    have ec (p : X × X) : (∑ i, c i p.1 * c i p.2) = (k p).re := by
      refine Eq.trans ?_ ((b.sum_inner_mul_inner (v p.1) (v p.2)).trans
        (real_inner_eq_re_inner ℂ ..))
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [c]
      rw [real_inner_comm (v p.1)]
    have em (μ : Measure (X × X)) :
        (∫ p, (∑ i, c i p.1 * c i p.2)^n ∂μ) = ∫ z : ℂ, z.re^n ∂μ.map k := by
      rw [integral_map (f := fun z : ℂ => z.re^n) hk.measurable.aemeasurable
        (Complex.continuous_re.pow n).aestronglyMeasurable]
      simp only [ec]
    change α.map k = (σ.prod σ).map k at law
    rw [em, em, law]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
