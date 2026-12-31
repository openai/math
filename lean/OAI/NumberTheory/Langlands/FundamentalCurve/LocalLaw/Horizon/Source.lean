module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.SpectrumDim
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.PoissonPW

/-!
# Source probability

For a dimension-spectrum wave the crossing inequality supplies a
probability with prescribed matrices (Eq33, used after rigidity).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma mean_of_density {f : G → ℝ}
    (cf : Continuous f) (p : ∀ x, 0 ≤ f x) (one : (Haar G).expect f = 1) :
    ∃ m : Mean G, ∀ X, matrix X m = row X f := by
  let ν := Haar G
  let m : Mean G :=
    { onC := fun g => ν.expect (fun x => f x * g x)
      addC := fun g h => by simp [mul_add,Mean.expect_add]
      smulC := fun a g => by
        simp [mul_left_comm (f _) a,Mean.expect_const_mul]
      constC := fun a => by simp [Mean.expect_mul_const,ν,one]
      nonnegC := fun g hg => ν.nonneg (cf.mul g.continuous)
        (fun x => mul_nonneg (p x) (hg x)) }
  have e (g) (cg : Continuous g) : m.expect g = ν.expect (fun x => f x * g x) :=
    m.expect_coe ⟨g,cg⟩
  refine ⟨m,fun X => dual_ext fun l => ?_⟩
  rw [matrix,row,Mean.dual_cen,Mean.dual_cen]
  simpa only [map_smul,smul_eq_mul] using!
    (e _ (l.continuous_of_finiteDimensional.comp (continuous_ρ X)))

variable [RowPW G] {f : ℝ → G → ℝ}

private def factor (n : ℕ) (a : ℝ) := ∑ i ∈ Finset.range n, Real.exp (-a) ^ i
private lemma source_a (h : Spectrum dimExp f) (sh : Shell f) {a} (ha : 0 < a) :
    ∃ m : Mean G, ∀ X, matrix X m = factor X.dim a • row X (f a) := by
  let z := Real.exp (-a)
  have p : 0 < 1-z := by simpa [z] using ha
  let r x := (1-z)⁻¹ * (f a x + -z * f (a+2*a) x)
  have c : Continuous r := continuous_const.mul ((h.continuous ha).add
    (continuous_const.mul (h.continuous (by positivity))))
  have n x : 0 ≤ r x := mul_nonneg (inv_nonneg.mpr p.le)
    (by rw [neg_mul]; exact sub_nonneg.mpr (sh.crossing ha ha x))
  have e : (Haar G).expect r = 1 := by
    unfold r
    rw [Mean.expect_const_mul,Mean.expect_add,Mean.expect_const_mul,
      h.mean_dim sh ha,h.mean_dim sh (by positivity),mul_one]
    exact inv_mul_cancel₀ p.ne'
  obtain ⟨m,hm⟩ := mean_of_density c n e
  refine ⟨m,fun X => ?_⟩
  unfold r at hm
  rw [hm,row_smul,row_add,row_smul,h.decay X ha (by linarith : a ≤ a+2*a), smul_smul,
    neg_mul]
  have eq : z * Real.exp (-dimExp X * (a+2*a-a)) = z ^ X.dim := by
    rw [show z = Real.exp (-a) from rfl,← Real.exp_nat_mul, ← Real.exp_add]
    unfold dimExp
    congr 1
    ring
  have w : 1 - z^X.dim = (1-z)*factor X.dim a := by
    have b : factor X.dim a * (z-1) = z^X.dim - 1 := geom_sum_mul z X.dim
    linarith
  rw [eq,neg_smul,← sub_eq_add_neg,← show (1-z^X.dim) • row X (f a) = row X (f a) - z^X.dim • row X (f a) from
    (sub_smul ..).trans (by rw [one_smul]),w,smul_smul,inv_mul_cancel_left₀ p.ne']

lemma source (h : Spectrum dimExp f) (sh : Shell f) :
    ∃ m, ∀ X t, 0 < t → row X (f t) = pRate X.dim t • matrix X m := by
  have : Nonempty (Mean G) := ⟨Haar G⟩
  choose! m hm using fun a ha => source_a h sh (a:=a) ha
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  obtain ⟨μ, lim⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_univ
    (f:=U.map m) (by simp)
  refine ⟨μ,fun X t ht => ?_⟩
  have tl : Tendsto (fun a => matrix X (m a)) U (𝓝 (matrix X μ)) :=
    ((continuous_matrix X).tendsto μ).comp lim.2
  have c : Continuous (factor X.dim) := by unfold factor; fun_prop
  have l : Tendsto (factor X.dim) U (𝓝 X.dim) := by
    simpa [factor] using (c.tendsto 0).mono_left
      ((Ultrafilter.of_le (𝓝[>] (0:ℝ))).trans nhdsWithin_le_nhds)
  have r : Tendsto (fun a => Real.exp (-dimExp X * (t-a))) U
      (𝓝 (Real.exp (-dimExp X*t))) := by
    simpa using ((show Continuous (fun a => Real.exp (-dimExp X * (t-a))) by
      fun_prop).tendsto 0).mono_left
        ((Ultrafilter.of_le (𝓝[>] (0:ℝ))).trans nhdsWithin_le_nhds)
  have nz : (X.dim : ℝ) ≠ 0 := by exact_mod_cast (RowPW.pos X).ne'
  apply smul_right_injective X.Mat nz
  dsimp only
  rw [smul_smul,pRate,mul_div_cancel₀ _ nz]
  refine tendsto_nhds_unique_of_eventuallyEq (l.smul tendsto_const_nhds) (r.smul tl) ?_
  apply Ultrafilter.of_le
  filter_upwards [Ioc_mem_nhdsGT ht] with a ha
  rw [hm a ha.1, h.decay X ha.1 ha.2,smul_comm]

variable [T2Space G]

omit [RowPW G] in
lemma row_conv {k : G → ℝ} (c : Continuous k) (m : Mean G) (X) :
    row X (fun x => m.expect fun a => k (a⁻¹*x)) = matrix X m * row X k := by
  rw [row_expect X m (f:=fun a x => k (a⁻¹*x)) (c.comp (continuous_fst.inv.mul continuous_snd))]
  simp only [row_left X c, inv_inv, Mean.cen_mul_const, matrix]

lemma mean_ext {m n : Mean G} (h : ∀ X, matrix X m = matrix X n) : m = n := by
  refine Mean.ext fun k c => ?_
  let φ x := k x⁻¹
  have cf : Continuous φ := c.comp continuous_inv
  let test (m : Mean G) (x : G) := m.expect fun a => φ (a⁻¹*x)
  have ct m : Continuous (test m) := m.continuous_mean (cf.comp (continuous_snd.inv.mul continuous_fst))
  have e : test m = test n := RowPW.ext (ct m) (ct n) (fun X => by
    unfold test
    rw [row_conv cf,row_conv cf,h])
  simpa [test,φ] using congrFun e 1

variable {k : ℝ → G → ℝ}

/-- Green multiplier data. -/
structure Green (k : ℝ → G → ℝ) : Prop where
  continuous {t} (ht : 0 < t) : Continuous (k t)
  fourier {t} (ht : 0 < t) (X) : row X (k t) = pRate X.dim t • 1

namespace Green

def layer (k : ℝ → G → ℝ) (m : Mean G) (t : ℝ) (x : G) :=
  m.expect fun a => k t (a⁻¹*x)

variable (K : Green k)
include K

omit [RowPW G] in
lemma row_layer {t} (ht : 0 < t) (m : Mean G) (X) :
    row X (layer k m t) = pRate X.dim t • matrix X m := by
  unfold layer
  rw [row_conv (K.continuous ht), K.fourier ht,mul_smul_comm,mul_one]

lemma existence (h : Spectrum dimExp f) (sh : Shell f) :
    ∃ m, ∀ t, 0 < t → f t = layer k m t := by
  obtain ⟨m,e⟩ := source h sh
  refine ⟨m, fun t ht => RowPW.ext (h.continuous ht)
    (m.continuous_mean ((K.continuous ht).comp (continuous_snd.inv.mul continuous_fst))) ?_⟩
  exact fun X => (e X t ht).trans (K.row_layer ht m X).symm

lemma embedding {t} (ht : 0 < t) :
    IsEmbedding (fun m => layer k m t) := by
  have c : Continuous (fun m => layer k m t) :=
    continuous_pi fun _ => Mean.continuous_expect _
  refine (c.isClosedEmbedding (fun m n e => mean_ext fun X => ?_)).isEmbedding
  have w := congrArg (row X) e
  rw [K.row_layer ht,K.row_layer ht] at w
  have d := RowPW.pos X
  exact smul_right_injective X.Mat (show pRate X.dim t ≠ 0 by unfold pRate; positivity) w

lemma parameter {Z : Type} [TopologicalSpace Z] {f : Z → ℝ → G → ℝ}
    (h : ∀ z, Spectrum dimExp (f z)) (sh : ∀ z, Shell (f z))
    (c : Continuous (fun z => f z 1)) :
    ∃ η : Z → Mean G, Continuous η ∧ ∀ z m, (∀ t, 0 < t → f z t = layer k m t) ↔ m = η z := by
  choose η e using fun z => K.existence (h z) (sh z)
  have b := K.embedding zero_lt_one
  refine ⟨η,b.continuous_iff.mpr (c.congr fun z => e z 1 zero_lt_one), fun z m =>
    ⟨fun p => b.injective ((p 1 zero_lt_one).symm.trans (e z 1 zero_lt_one)), ?_⟩⟩
  rintro rfl
  exact e z

end Green

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
