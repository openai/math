module

public import OAI.Yamabe.Monopole.NearestPoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace OAI

/-!
# Calibration tubes: general construction
-/

noncomputable section
open Set Function Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

public section

/-!
Extend equivariant families along compact orbits.
-/

namespace Yamabe.Monopole.NormalTube.Representation
variable {G L E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (R : Representation G L E) (x : ι → E) (f : ι → G → E → F)

@[expose] def union : Set E := ⋃ i, R.orbit (x i)

theorem act_mem_union (i : ι) (g : G) : R.act g (x i) ∈ R.union x :=
  mem_iUnion.mpr ⟨i, g, rfl⟩

theorem self_mem_union (i : ι) : x i ∈ R.union x :=
  mem_iUnion.mpr ⟨i, R.mem_orbit_self _⟩

structure EquivariantGerms : Prop where
  congr (i : ι) (g h : G) (y : E) :
    R.act g (x i) = R.act h (x i) → f i g y = f i h y
  smooth (i : ι) (g : G) :
    ContDiff ℝ ∞ (fun z : L × E => f i (R.exp z.1 * g) z.2)

structure Extended (u : E → F) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u
  local_eq (i : ι) : ∀ᶠ y in 𝓝 (x i), ∃ g, u y = f i g y
  normal (i : ι) :
    ∀ᶠ y in 𝓝 (x i), y - x i ∈ (R.tangent (x i))ᗮ → u y = f i 1 y
  range (y : E) : ∃ i g, ∃ t ∈ Icc (0 : ℝ) 1, u y = t • f i g y
  equivariant {a : E → E} {b : F → F} (ha : Isometry a)
     (himg : a '' (R.union x) = R.union x)
     (hb : ∀ (r : ℝ) z, b (r • z) = r • b z)
     (ht : ∀ i g, ∃ j h, a (R.act g (x i)) = R.act h (x j) ∧
        ∀ y, f j h (a y) = b (f i g y))
     (y : E) : u (a y) = b (u y)

@[expose] def Separate : Prop :=
  ∀ i j g h, R.act g (x i) = R.act h (x j) → i = j

variable [CompactSpace G] [IsTopologicalGroup G] [Finite ι] [Nonempty ι]
  [FiniteDimensional ℝ E]

omit [IsTopologicalGroup G] [Nonempty ι] [FiniteDimensional ℝ E] in
theorem isCompact_union : IsCompact (R.union x) :=
  isCompact_iUnion fun i => R.isCompact_orbit (x i)

omit [CompactSpace G] [IsTopologicalGroup G] [Finite ι] [FiniteDimensional ℝ E] in
theorem union_nonempty : (R.union x).Nonempty :=
  ⟨_, R.self_mem_union x (Classical.arbitrary ι)⟩

variable {R x f}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
private theorem exists_raw (hs : R.Separate x) (hf : R.EquivariantGerms x f) :
    ∃ u : E → F, ∀ i g y, nearestPoint (R.union x) y = R.act g (x i) →
      u y = f i g y := by
  have h (y : E) : nearestPoint (R.union x) y ∈ R.union x :=
    (nearestPoint_spec (exists_near (R.isCompact_union x) (R.union_nonempty x) y)).1
  have key (y : E) : ∃ i g, R.act g (x i) = nearestPoint (R.union x) y :=
    mem_iUnion.mp (h y)
  choose i g he using key
  refine ⟨fun y => f (i y) (g y) y, ?_⟩
  intro j h y hy
  have eq := (he y).trans hy
  obtain rfl := hs _ _ _ _ eq
  exact hf.congr _ _ _ _ eq

omit [IsTopologicalGroup G] [Nonempty ι] [FiniteDimensional ℝ E] in
private theorem near_union_local (i : ι) (p : E) (hp : p ∈ R.orbit (x i)) :
    ∀ᶠ y in 𝓝 p, ∀ q, IsNearestPoint (R.union x) y q → IsNearestPoint (R.orbit p) y q := by
  have he : ∀ᶠ q in 𝓝 p, ∀ j, q ∈ R.orbit (x j) → q ∈ R.orbit p := by
    rw [eventually_all]
    intro j
    by_cases h : p ∈ R.orbit (x j)
    · rw [R.orbit_eq h]
      exact Eventually.of_forall (fun _ h => h)
    · filter_upwards [(R.isCompact_orbit (x j)).isClosed.isOpen_compl.mem_nhds h]
        with q hq hq' using (hq hq').elim
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [ball_mem_nhds p (half_pos hr)] with y hy q hq
  have hd : dist q p < r :=
    calc
      _ ≤ 2 * dist y p := hq.dist_base_le (mem_iUnion.mpr ⟨i, hp⟩)
      _ < r := by rw [mul_comm]; exact (lt_div_iff₀ (by norm_num)).mp hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp hq.1
  exact ⟨hr' hd j hj, fun z hz =>
    hq.2 z (mem_iUnion.mpr ⟨i, R.orbit_eq hp ▸ hz⟩)⟩

private theorem union_local (i : ι) (p : E) (hp : p ∈ R.orbit (x i)) :
    ∀ᶠ y in 𝓝 p, HasUniqueNearestPoint (R.union x) y ∧
      nearestPoint (R.union x) y = nearestPoint (R.orbit p) y := by
  filter_upwards [near_union_local i p hp, R.eventually_contDiffAt_nearestPoint p] with y hn hy
  have hf := nearestPoint_spec (exists_near (R.isCompact_union x) (R.union_nonempty x) y)
  exact ⟨⟨_, hf, fun q hq => ExistsUnique.unique hy.1 (hn q hq) (hn _ hf)⟩,
    (hy.1.nearestPoint_eq (hn _ hf)).symm⟩

variable {u : E → F}

private theorem raw_local (hf : R.EquivariantGerms x f)
    (hu : ∀ i g y, nearestPoint (R.union x) y = R.act g (x i) → u y = f i g y)
    {p : E} (hp : p ∈ R.union x) :
    ∀ᶠ y in 𝓝 p, HasUniqueNearestPoint (R.union x) y ∧ ContDiffAt ℝ ∞ u y ∧
      ContDiffAt ℝ ∞ (fun z => infDist z (R.union x) ^ 2) y := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨g, hg⟩ := hi
  change R.act g (x i) = p at hg
  obtain ⟨a, -, ha⟩ := R.tube p
  have key : ∀ᶠ y in 𝓝 p,
      ContDiffAt ℝ ∞ a y ∧ HasUniqueNearestPoint (R.union x) y ∧
      nearestPoint (R.union x) y = R.act (R.exp (a y)) p := by
    filter_upwards [ha, union_local i p ⟨g, hg⟩] with y ha hy
    exact ⟨ha.1, hy.1, hy.2.trans ha.2.2.1⟩
  filter_upwards [key.eventually_nhds] with y hy
  obtain ⟨hd, hy', -⟩ := hy.self_of_nhds
  refine ⟨hy', ?_, ?_⟩
  · have h := (hf.smooth i g).contDiffAt.comp y (hd.prodMk contDiffAt_id)
    apply h.congr_of_eventuallyEq
    filter_upwards [hy] with z hz
    exact hu i (R.exp (a z) * g) z (by rw [hz.2.2, R.act_mul, hg])
  · have h : ContDiffAt ℝ ∞ (fun z => R.act (R.exp (a z)) p) y :=
      (R.smooth.contDiffAt.comp y hd).clm_apply contDiffAt_const
    apply ((contDiffAt_id.sub h).norm_sq ℝ).congr_of_eventuallyEq
    filter_upwards [hy] with z hz
    simp only [← hz.2.1.dist_eq, hz.2.2, dist_eq_norm, id]

private theorem bump {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, b t ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ t in 𝓝 0, b t = 1) ∧ (∀ t : ℝ, r ≤ t → b (t^2) = 0) := by
  let a := fun t : ℝ => 2 - 2 * (t / r^2)
  have ha : ContDiff ℝ ∞ a :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const _))
  refine ⟨Real.smoothTransition ∘ a, Real.smoothTransition.contDiff.comp ha,
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · filter_upwards [ha.continuous.continuousAt (lt_mem_nhds (show 1 < a 0 by simp [a]))]
      with t ht
    exact Real.smoothTransition.one_of_one_le (le_of_lt ht)
  · intro t ht
    have h : 1 ≤ t^2 / r^2 := (one_le_div (by positivity)).mpr (by gcongr)
    exact Real.smoothTransition.zero_of_nonpos (show a (t^2) ≤ 0 from
      sub_nonpos.mpr (le_mul_of_one_le_right (by norm_num) h))

theorem EquivariantGerms.extend (hf : R.EquivariantGerms x f) (hs : R.Separate x) :
    ∃ v : E → F, R.Extended x f v := by
  obtain ⟨u, hu⟩ := exists_raw hs hf
  let K := R.union x
  let d := fun z => infDist z K ^ 2
  have hloc : K ⊆ interior {y | HasUniqueNearestPoint K y ∧ ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ d y} :=
    fun _ hy => mem_interior_iff_mem_nhds.mpr (raw_local hf hu hy)
  have hc : IsCompact K := R.isCompact_union x
  obtain ⟨r, hr, ht⟩ := hc.exists_cthickening_subset_open isOpen_interior hloc
  replace ht : ∀ y ∈ cthickening r K,
      HasUniqueNearestPoint K y ∧ ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ d y :=
    fun _ h => (ht.trans interior_subset) h
  obtain ⟨b, hb, hb01, hb1, hb0⟩ := bump hr
  have hzero {y : E} (hy : y ∉ cthickening r K) : b (d y) = 0 := by
    apply hb0
    by_contra! h
    exact hy (thickening_subset_cthickening _ _
      ((mem_thickening_iff_infDist_lt (R.union_nonempty x)).mpr h))
  have hone (i : ι) : ∀ᶠ y in 𝓝 (x i), b (d y) = 1 := by
    have hd : Tendsto d (𝓝 (x i)) (𝓝 0) := by
      have hi : x i ∈ K := R.self_mem_union x i
      have hd' : Continuous d := (continuous_infDist_pt K).pow 2
      simpa [d, infDist_zero_of_mem hi] using hd'.tendsto (x i)
    exact hd.eventually hb1
  have rep (y : E) : ∃ i g, nearestPoint K y = R.act g (x i) := by
    obtain ⟨i, g, hg⟩ := mem_iUnion.mp
      (nearestPoint_spec (exists_near hc (R.union_nonempty x) y)).1
    exact ⟨i, g, hg.symm⟩
  refine ⟨fun y => b (d y) • u y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ cthickening r K
    · exact (hb.contDiffAt.comp y (ht y hy).2.2).smul (ht y hy).2.1
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hy] with z hz
      simp only [hzero hz, zero_smul]
  · let : ProperSpace E := FiniteDimensional.proper_real E
    apply HasCompactSupport.of_support_subset_isCompact (hc.cthickening (r := r))
    intro y hy
    by_contra h
    exact hy (by simp only [hzero h, zero_smul])
  · intro i
    filter_upwards [hone i, union_local i _ (R.mem_orbit_self (x i)),
      R.eventually_contDiffAt_nearestPoint (x i)] with y hy he hg
    obtain ⟨g, hg'⟩ := hg.1.mem
    exact ⟨g, by rw [hy, one_smul]; exact hu i g y (he.2.trans hg'.symm)⟩
  · intro i
    filter_upwards [hone i, union_local i _ (R.mem_orbit_self (x i)),
      R.eventually_nearestPoint_normal (x i)] with y hy he hf hn
    rw [hy, one_smul]
    exact hu i 1 y (by rw [he.2, hf hn, R.act_one])
  · intro y
    obtain ⟨i, g, hg⟩ := rep y
    exact ⟨i, g, _, hb01 (d y), by rw [hu i g y hg]⟩
  · intro a c ha himg hc' htr y
    change a '' K = K at himg
    have hd : d (a y) = d y :=
      congrArg (· ^ 2) (by simpa only [himg] using (infDist_image (t := K) (x := y) ha))
    rw [hd, hc']
    by_cases hy : y ∈ cthickening r K
    · obtain ⟨i, g, hg⟩ := rep y
      obtain ⟨j, h, he, hf⟩ := htr i g
      have he' : nearestPoint K (a y) = R.act h (x j) := by
        rw [(ht y hy).1.map_nearestPoint ha himg, hg, he]
      rw [hu i g y hg, hu j h (a y) he', hf]
    · rw [hzero hy, zero_smul, zero_smul]

end Yamabe.Monopole.NormalTube.Representation

/-!
From a polynomial normal formula to an invariant function's two-jet.
-/

namespace Yamabe.Monopole.NormalTube.Representation
variable {G L E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (R : Representation G L E)
variable (f : E → F) (x : E) (a : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F)

structure NormalJet : Prop where
  smooth : ContDiff ℝ ∞ f
  invariant (g : G) (y : E) : f (R.act g y) = f y
  symm (n m : E) : B n m = B m n
  orthogonal (v : L) : a (R.differential x v) = 0
  normal : ∀ᶠ y in 𝓝 x, y - x ∈ (R.tangent x)ᗮ →
    f y = a (y - x) + (2⁻¹ : ℝ) • B (y - x) (y - x)

namespace NormalJet

private theorem line (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

variable {R f x a B} (h : R.NormalJet f x a B)
include h

private theorem first_tangent (y : E) (v : L) :
    fderiv ℝ f y (R.differential y v) = 0 := by
  have hd := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (R.hasDerivAt_flow y v 0)
  simp only [comp_def, h.invariant, zero_smul, R.exp_zero, R.act_one] at hd
  exact hd.unique (hasDerivAt_const _ _)

private theorem first_normal (n : E) (hn : n ∈ (R.tangent x)ᗮ) :
    ∀ᶠ y in 𝓝 x, y - x ∈ (R.tangent x)ᗮ →
      fderiv ℝ f y n = a n + B n (y - x) := by
  filter_upwards [h.normal.eventually_nhds] with y hy hy'
  have hd := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (line y n)
  simp only [zero_smul, add_zero] at hd
  apply hd.unique
  have hp := (line y n).sub_const x
  have hq := (a.hasFDerivAt.comp_hasDerivAt 0 hp).add
    (((B.hasFDerivAt.comp_hasDerivAt 0 hp).clm_apply hp).const_smul (2⁻¹ : ℝ))
  simp only [comp_def, zero_smul, add_zero, ← h.symm n, ← two_smul ℝ,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at hq
  apply hq.congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => y + t • n) (𝓝 0) (𝓝 y) := by
    simpa using (line y n).continuousAt.tendsto
  filter_upwards [ht.eventually hy] with t ht'
  apply ht'
  rw [add_sub_right_comm]
  exact Submodule.add_mem _ hy' (Submodule.smul_mem _ _ hn)

variable [FiniteDimensional ℝ E]

omit h in
private theorem decomp (R : Representation G L E) (x v : E) :
    ∃ w, ∃ n ∈ (R.tangent x)ᗮ, v = R.differential x w + n := by
  obtain ⟨_, ⟨w, rfl⟩, n, hn, he⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := R.tangent x) v
  exact ⟨w, n, hn, he⟩

theorem first : fderiv ℝ f x = a := by
  ext v
  obtain ⟨w, n, hn, rfl⟩ := decomp R x v
  rw [map_add, map_add, h.first_tangent, h.orthogonal]
  simpa using (h.first_normal n hn).self_of_nhds (by simp)

omit [FiniteDimensional ℝ E] in
private theorem line2 (n : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • n))
      (fderiv ℝ (fderiv ℝ f) x n) 0 := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ f) := h.smooth.fderiv_right (by simp)
  simpa using! (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (line x n)

omit [FiniteDimensional ℝ E] in
private theorem second_normal (n m : E) (hn : n ∈ (R.tangent x)ᗮ)
    (hm : m ∈ (R.tangent x)ᗮ) :
    fderiv ℝ (fderiv ℝ f) x n m = B n m := by
  have hd := (h.line2 n).clm_apply (hasDerivAt_const (0 : ℝ) m)
  simp only [map_zero, add_zero] at hd
  apply hd.unique
  rw [h.symm]
  have hp := ((B m).hasFDerivAt.comp_hasDerivAt 0 ((line x n).sub_const x)).const_add (a m)
  apply hp.congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => x + t • n) (𝓝 0) (𝓝 x) := by
    simpa using (line x n).continuousAt.tendsto
  filter_upwards [ht.eventually (h.first_normal m hm)] with t ht'
  exact ht' (by rw [add_sub_cancel_left]; exact Submodule.smul_mem _ _ hn)

/-- If the mixed block of `B` agrees with invariance, then Hessian `= B`. -/
theorem second (A : L → E →L[ℝ] E)
    (hA : ∀ v y, R.differential y v = A v y)
    (hb : ∀ v y, B (A v x) y = - a (A v y)) :
    fderiv ℝ (fderiv ℝ f) x = B := by
  have mixed (n : E) (v : L) :
      fderiv ℝ (fderiv ℝ f) x n (R.differential x v) = B n (R.differential x v) := by
    rw [h.symm, hA, hb, eq_neg_iff_add_eq_zero]
    have hd := (h.line2 n).clm_apply ((A v).hasFDerivAt.comp_hasDerivAt 0 (line x n))
    simp only [comp_def, zero_smul, add_zero, h.first] at hd
    apply hd.unique
    apply (hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => by simp only [← hA, h.first_tangent]
  ext n m
  obtain ⟨v, m, hm, rfl⟩ := decomp R x m
  rw [map_add, map_add, mixed, add_right_inj]
  rw [h.smooth.contDiffAt.isSymmSndFDerivAt (by simp) n m, h.symm]
  obtain ⟨w, n, hn, rfl⟩ := decomp R x n
  rw [map_add, map_add, mixed, h.second_normal _ _ hm hn]

end NormalJet
end Yamabe.Monopole.NormalTube.Representation

end

@[expose] public section

/-!
Abstract finite-dimensional algebra input for the calibration tubes.
-/

namespace Yamabe.Monopole.NormalTube

variable (G L E ι : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Data required for the calibration one-forms. -/
structure Model where
  /-- Compact gauge action. -/
  action : Representation G L E
  /-- Infinitesimal gauge action. -/
  infinitesimalAction : L → E →L[ℝ] E
  diff_eq (y : E) (T : L) : action.differential y T = infinitesimalAction T y
  /-- Adjoint. -/
  ad : G → L →L[ℝ] L
  ad_one (T : L) : ad 1 T = T
  ad_mul (g h : G) (T : L) : ad (g * h) T = ad g (ad h T)
  ad_inner (g : G) (T U : L) : ⟪ad g T, ad g U⟫ = ⟪T, U⟫
  ad_smooth (T : L) : ContDiff ℝ ∞ (fun v => ad (action.exp v) T)
  ad_act (g : G) (T : L) (y : E) : infinitesimalAction (ad g T) (action.act g y) = action.act g (infinitesimalAction T y)
  /-- H-projection. -/
  lieProjection : L →L[ℝ] L
  lieProjection_ad (g : G) (T : L) : lieProjection (ad g T) = ad g (lieProjection T)
  /-- Basepoints. -/
  basepoint : ι → E
  separate : action.Separate basepoint
  grade : ι → L
  stab (i : ι) (g : G) : action.act g (basepoint i) = basepoint i → ad g (grade i) = grade i
  regularIndex : ι
  free : Injective (fun T => infinitesimalAction T (basepoint regularIndex))
  /-- Complex symplectic form. -/
  symplecticForm : E →L[ℝ] E →L[ℝ] ℂ
  symplecticForm_invariant (g : G) (v w : E) : symplecticForm (action.act g v) (action.act g w) = symplecticForm v w
  moment (i : ι) (T : L) : symplecticForm (basepoint i) (infinitesimalAction T (basepoint i)) = 0
  /-- Twice normal projection (to kernel of moment derivative). -/
  twiceNormalProjection : E →L[ℝ] E
  twiceNormalProjection_comm (u : E →L[ℝ] E) (hu : Isometry u)
    (hk : ∀ v, (∀ T, symplecticForm (u v) (infinitesimalAction T (basepoint regularIndex)) = 0) ↔ (∀ T, symplecticForm v (infinitesimalAction T (basepoint regularIndex)) = 0))
    (v : E) : twiceNormalProjection (u v) = u (twiceNormalProjection v)
  twiceNormalProjection_action (T : L) : twiceNormalProjection (infinitesimalAction T (basepoint regularIndex)) = 0
  symm (v w : E) : symplecticForm (v - twiceNormalProjection v) w = symplecticForm (w - twiceNormalProjection w) v

variable {G L E ι}

namespace Model

variable (D : Model G L E ι)

theorem ad_inv_ad (g : G) (T : L) : D.ad g⁻¹ (D.ad g T) = T := by
  rw [← D.ad_mul, inv_mul_cancel, D.ad_one]

theorem ad_surj (g : G) : Surjective (D.ad g) :=
  fun T => ⟨D.ad g⁻¹ T, by rw [← D.ad_mul, mul_inv_cancel, D.ad_one]⟩

/-- A symmetry preserving the data. -/
structure Symmetry where
  u : E →L[ℝ] E
  v : L →L[ℝ] L
  z : ℂ →L[ℝ] ℂ
  s : ℝ
  iso : Isometry u
  inner (T U : L) : ⟪v T, v U⟫ = ⟪T, U⟫
  surj : Surjective v
  inj : Injective z
  om (a b : E) : D.symplecticForm (u a) (u b) = z (D.symplecticForm a b)
  act (T : L) (a : E) : D.infinitesimalAction (v T) (u a) = u (D.infinitesimalAction T a)
  part (T : L) : D.lieProjection (v T) = v (D.lieProjection T)
  image : u '' D.action.union D.basepoint = D.action.union D.basepoint
  transports (i : ι) (g : G) : ∃ j h,
    (i = D.regularIndex ↔ j = D.regularIndex) ∧
    u (D.action.act g (D.basepoint i)) = D.action.act h (D.basepoint j) ∧
    D.ad h (D.grade j) = s • v (D.ad g (D.grade i))

def gauge (k : G) : D.Symmetry where
  u := D.action.act k
  v := D.ad k
  z := .id _ _
  s := 1
  iso := D.action.isometry k
  inner := D.ad_inner k
  surj := D.ad_surj k
  inj := injective_id
  om := D.symplecticForm_invariant k
  act := D.ad_act k
  part := D.lieProjection_ad k
  image := by simp only [Representation.union, image_iUnion, D.action.image_orbit]
  transports i g := ⟨i, k * g, Iff.rfl, (D.action.act_mul ..).symm, by rw [D.ad_mul, one_smul]⟩

/-- Build symmetries for phase and j. -/
def twist (u : E →L[ℝ] E) (z : ℂ →L[ℝ] ℂ) (s : ℝ)
    (iso : Isometry u) (inj : Injective z)
    (om : ∀ a b, D.symplecticForm (u a) (u b) = z (D.symplecticForm a b))
    (comm : ∀ g a, u (D.action.act g a) = D.action.act g (u a))
    (act : ∀ T a, D.infinitesimalAction T (u a) = u (D.infinitesimalAction T a))
    (image : u '' D.action.union D.basepoint = D.action.union D.basepoint)
    (lift : ∀ i, ∃ j g, (i = D.regularIndex ↔ j = D.regularIndex) ∧
       D.action.act g (D.basepoint j) = u (D.basepoint i) ∧ D.ad g (D.grade j) = s • D.grade i) :
    D.Symmetry where
  u := u
  v := .id _ _
  z := z
  s := s
  iso := iso
  inner _ _ := rfl
  surj := surjective_id
  inj := inj
  om := om
  act := act
  part _ := rfl
  image := image
  transports i g := by
    obtain ⟨j, h, he, hx, hg⟩ := lift i
    refine ⟨j, g * h, he, ?_, ?_⟩
    · rw [comm, D.action.act_mul, hx]
    · rw [D.ad_mul, hg, map_smul]; rfl

/-- Identity symmetry (pointwise defeq id). -/
def refl : D.Symmetry :=
  D.twist (.id _ _) (.id _ _) 1 isometry_id injective_id (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (image_id _)
    (fun i => ⟨i, 1, Iff.rfl, D.action.act_one _, by rw [D.ad_one, one_smul]⟩)

variable {D} (S : D.Symmetry)

structure TransportsOrbit (i : ι) (g : G) (j : ι) (h : G) : Prop where
  reg : i = D.regularIndex ↔ j = D.regularIndex
  point : S.u (D.action.act g (D.basepoint i)) = D.action.act h (D.basepoint j)
  grade : D.ad h (D.grade j) = S.s • S.v (D.ad g (D.grade i))

theorem Symmetry.carry (i : ι) (g : G) : ∃ j h, TransportsOrbit S i g j h := by
  obtain ⟨j, h, h1, h2, h3⟩ := S.transports i g
  exact ⟨j, h, h1, h2, h3⟩

theorem refl_carry {i : ι} {g h : G}
    (he : D.action.act g (D.basepoint i) = D.action.act h (D.basepoint i)) :
    TransportsOrbit D.refl i g i h := by
  refine ⟨Iff.rfl, he, ?_⟩
  change _ = (1 : ℝ) • D.ad g _
  have hs := D.stab i (g⁻¹ * h) (by rw [D.action.act_mul, ← he, D.action.act_inv_act])
  simpa only [← D.ad_mul, mul_inv_cancel_left, one_smul] using congrArg (D.ad g) hs

variable (D)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Regular (u : E → F) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u

def OnNormal (i : ι) (p : E → Prop) : Prop :=
  ∀ᶠ y in 𝓝 (D.basepoint i), y - D.basepoint i ∈ (D.action.tangent (D.basepoint i))ᗮ → p y

theorem onNormal_iff (i : ι) (p : E → Prop) :
    D.OnNormal i p ↔ ∀ᶠ y in 𝓝 (D.basepoint i), (∀ T, ⟪D.infinitesimalAction T (D.basepoint i), y - D.basepoint i⟫ = 0) → p y := by
  have hn (n : E) : n ∈ (D.action.tangent (D.basepoint i))ᗮ ↔ ∀ T, ⟪D.infinitesimalAction T (D.basepoint i), n⟫ = 0 := by
    simp only [← D.diff_eq]
    constructor
    · exact fun h T => h _ ⟨T, rfl⟩
    · rintro h _ ⟨T, rfl⟩
      exact h T
  simp only [OnNormal, hn]

variable [CompactSpace G] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ E] [Finite ι] [Nonempty ι] [DecidableEq ι]

omit [FiniteDimensional ℝ L] [DecidableEq ι] in
theorem extend (f : ι → G → E → F) (w : D.Symmetry → F →L[ℝ] F)
    (wid : ∀ a, w D.refl a = a)
    (eqn : ∀ S i g j h, TransportsOrbit S i g j h → ∀ y, f j h (S.u y) = w S (f i g y))
    (smooth : ∀ i g, ContDiff ℝ ∞ (fun z : L × E => f i (D.action.exp z.1 * g) z.2)) :
    ∃ u : E → F, Regular u ∧ (∀ S : D.Symmetry, ∀ y, u (S.u y) = w S (u y)) ∧
      D.action.Extended D.basepoint f u := by
  have hf : D.action.EquivariantGerms D.basepoint f := by
    refine ⟨?_, smooth⟩
    intro i g h y he
    have ht := eqn _ _ _ _ _ (refl_carry he) y
    rw [wid] at ht
    exact ht.symm
  obtain ⟨u, hu⟩ := hf.extend D.separate
  refine ⟨u, ⟨hu.smooth, hu.compact⟩, ?_, hu⟩
  intro S
  refine hu.equivariant S.iso S.image (map_smul (w S)) ?_
  intro i g
  obtain ⟨j, h, hh⟩ := S.carry i g
  exact ⟨j, h, hh.point, eqn S i g j h hh⟩

structure InvariantCutoff (u : E → ℝ) : Prop extends Regular u where
  equation (S : D.Symmetry) (y : E) : u (S.u y) = u y
  range (y : E) : u y ∈ Icc (0 : ℝ) 1
  near (i : ι) : ∀ᶠ y in 𝓝 (D.basepoint i), u y = if i = D.regularIndex then 0 else 1

omit [FiniteDimensional ℝ L] in
theorem exists_invariantCutoff : ∃ u, D.InvariantCutoff u := by
  let f : ι → G → E → ℝ := fun i _ _ => if i = D.regularIndex then 0 else 1
  have eqn (S : D.Symmetry) (i g j h) (hc : TransportsOrbit S i g j h) (y : E) :
      f j h (S.u y) = f i g y := by simp only [f, hc.reg]
  obtain ⟨u, hr, he, hu⟩ := D.extend f (fun _ => .id _ _) (fun _ => rfl) eqn
    (fun _ _ => contDiff_const)
  refine ⟨u, hr, he, ?_, ?_⟩
  · intro y
    obtain ⟨i, g, t, ht, hy⟩ := hu.range y
    rw [hy]
    dsimp only [f]
    split
    · rw [smul_zero]; exact left_mem_Icc.mpr zero_le_one
    · rw [smul_eq_mul, mul_one]; exact ht
  · intro i
    filter_upwards [hu.local_eq i] with y hy
    obtain ⟨g, hg⟩ := hy
    exact hg

structure EquivariantGrading (u : E → L) : Prop extends Regular u where
  equation (S : D.Symmetry) (y : E) : u (S.u y) = S.s • S.v (u y)
  normal (i : ι) : D.OnNormal i (fun y => u y = D.grade i)

omit [FiniteDimensional ℝ L] [DecidableEq ι] in
theorem exists_grade : ∃ u, D.EquivariantGrading u := by
  let f : ι → G → E → L := fun i g _ => D.ad g (D.grade i)
  have hs (i : ι) (g : G) : ContDiff ℝ ∞ (fun z : L × E => f i (D.action.exp z.1 * g) z.2) := by
    simp only [f, D.ad_mul]
    exact (D.ad_smooth _).comp contDiff_fst
  obtain ⟨u, hr, he, hu⟩ := D.extend f (fun S => S.s • S.v) (fun a => one_smul ℝ a)
    (fun _ _ _ _ _ hc _ => hc.grade) hs
  refine ⟨u, hr, he, fun i => ?_⟩
  simpa only [OnNormal, f, D.ad_one] using hu.normal i

end Model
end Yamabe.Monopole.NormalTube

end

/-!
Construct the correction Φ with prescribed Hessian at the regular basepoint.
-/

namespace Yamabe.Monopole.NormalTube.Model

variable {G L E ι : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (D : Model G L E ι)

public structure PrescribedSymplecticJet (u : E → ℂ) : Prop extends Regular u where
  equation (S : D.Symmetry) (y : E) : u (S.u y) = S.z (u y)
  first (i : ι) (m : E) : fderiv ℝ u (D.basepoint i) m = D.symplecticForm (D.basepoint i) m
  second (m n : E) :
    fderiv ℝ (fderiv ℝ u) (D.basepoint D.regularIndex) m n = D.symplecticForm (m - D.twiceNormalProjection m) n

variable [DecidableEq ι]

private def prescribedHessian (i : ι) : E →L[ℝ] E →L[ℝ] ℂ :=
  if i = D.regularIndex then D.symplecticForm.comp (.id _ _ - D.twiceNormalProjection) else 0

private theorem prescribedHessian_apply (m n : E) :
    D.prescribedHessian D.regularIndex m n = D.symplecticForm (m - D.twiceNormalProjection m) n := by
  rw [prescribedHessian, ite_eq_left rfl]; rfl

private theorem prescribedHessian_symm (i : ι) (m n : E) :
    D.prescribedHessian i m n = D.prescribedHessian i n m := by
  by_cases hi : i = D.regularIndex
  · rw [hi, D.prescribedHessian_apply, D.prescribedHessian_apply, D.symm]
  · simp [prescribedHessian, hi]

private def poly (i : ι) (n : E) : ℂ :=
  D.symplecticForm (D.basepoint i) n + (2⁻¹ : ℝ) • D.prescribedHessian i n n

private def patch (i : ι) (g : G) (y : E) : ℂ :=
  D.poly i (D.action.act g⁻¹ y - D.basepoint i)

private theorem patch_smooth (i : ι) (g : G) :
    ContDiff ℝ ∞ (fun z : L × E => D.patch i (D.action.exp z.1 * g) z.2) := by
  have hp : ContDiff ℝ ∞ (D.poly i) :=
    (D.symplecticForm _).contDiff.add
      ((contDiff_const (c := (2⁻¹ : ℝ))).smul ((D.prescribedHessian i).contDiff.clm_apply contDiff_id))
  simp only [patch, mul_inv_rev, D.action.act_mul, ← D.action.exp_neg]
  have hn : ContDiff ℝ ∞ (fun z : L × E =>
      D.action.act g⁻¹ (D.action.act (D.action.exp (-z.1)) z.2) - D.basepoint i) :=
    ((D.action.act g⁻¹).contDiff.comp
      ((D.action.smooth.comp contDiff_fst.neg).clm_apply contDiff_snd)).sub contDiff_const
  exact hp.comp hn

private theorem poly_equiv (i j : ι) (he : i = D.regularIndex ↔ j = D.regularIndex)
    (u : E →L[ℝ] E) (v : L → L) (z : ℂ →L[ℝ] ℂ)
    (hu : Isometry u) (hv : Surjective v) (hz : Injective z)
    (hx : u (D.basepoint i) = D.basepoint j)
    (hom : ∀ a b, D.symplecticForm (u a) (u b) = z (D.symplecticForm a b))
    (ha : ∀ T, D.infinitesimalAction (v T) (D.basepoint j) = u (D.infinitesimalAction T (D.basepoint i)))
    (n : E) : D.poly j (u n) = z (D.poly i n) := by
  have hb : D.prescribedHessian j (u n) (u n) = z (D.prescribedHessian i n n) := by
    by_cases hi : i = D.regularIndex
    · have hj := he.mp hi
      subst i j
      have hp : D.twiceNormalProjection (u n) = u (D.twiceNormalProjection n) := by
        refine D.twiceNormalProjection_comm u hu (fun a => ?_) n
        rw [hv.forall]
        simp only [ha, hom, map_eq_zero_iff z hz]
      rw [D.prescribedHessian_apply, D.prescribedHessian_apply, hp, ← map_sub, hom]
    · simp [prescribedHessian, hi, he.not.mp hi]
  rw [poly, poly, ← hx, hom, hb, map_add, map_smul]

private theorem patch_equiv (S : D.Symmetry) (i g j h) (hc : TransportsOrbit S i g j h) (y : E) :
    D.patch j h (S.u y) = S.z (D.patch i g y) := by
  let u := (D.action.act h⁻¹).comp (S.u.comp (D.action.act g))
  let v := (D.ad h⁻¹) ∘ S.v ∘ (D.ad g)
  have hu (a : E) : u a = D.action.act h⁻¹ (S.u (D.action.act g a)) := rfl
  have hx : u (D.basepoint i) = D.basepoint j := by rw [hu, hc.point, D.action.act_inv_act]
  have hn : u (D.action.act g⁻¹ y - D.basepoint i) = D.action.act h⁻¹ (S.u y) - D.basepoint j := by
    rw [map_sub, hx, hu, D.action.act_act_inv]
  rw [patch, patch, ← hn]
  refine D.poly_equiv i j hc.reg u v S.z
    ((D.action.isometry _).comp (S.iso.comp (D.action.isometry _)))
    ((D.ad_surj _).comp (S.surj.comp (D.ad_surj _))) S.inj hx ?_ ?_ _
  · intro a b
    rw [hu, hu, D.symplecticForm_invariant, S.om, D.symplecticForm_invariant]
  · intro T
    rw [← hx]
    simp only [hu, v, comp_apply, D.ad_act, S.act]

private theorem mixed (T : L) (y : E) :
    D.prescribedHessian D.regularIndex (D.infinitesimalAction T (D.basepoint D.regularIndex)) y = - D.symplecticForm (D.basepoint D.regularIndex) (D.infinitesimalAction T y) := by
  have hd := ((D.symplecticForm.hasFDerivAt.comp_hasDerivAt 0 (D.action.hasDerivAt_flow
    (D.basepoint D.regularIndex) T 0)).clm_apply (D.action.hasDerivAt_flow y T 0))
  simp only [comp_def, D.symplecticForm_invariant, zero_smul, D.action.exp_zero, D.action.act_one, D.diff_eq] at hd
  rw [D.prescribedHessian_apply, D.twiceNormalProjection_action, sub_zero, eq_neg_iff_add_eq_zero]
  exact hd.unique (hasDerivAt_const _ _)

variable [CompactSpace G] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ E] [Finite ι] [Nonempty ι]

omit [FiniteDimensional ℝ L] in
public theorem exists_prescribedSymplecticJet : ∃ u, D.PrescribedSymplecticJet u := by
  obtain ⟨u, hr, he, hu⟩ := D.extend D.patch (fun S => S.z) (fun _ => rfl)
    D.patch_equiv D.patch_smooth
  have jet (i : ι) : D.action.NormalJet u (D.basepoint i) (D.symplecticForm (D.basepoint i)) (D.prescribedHessian i) := by
    refine ⟨hr.smooth, fun g => he (D.gauge g), D.prescribedHessian_symm i, ?_, ?_⟩
    · intro T
      rw [D.diff_eq, D.moment]
    · simpa only [patch, poly, inv_one, D.action.act_one] using hu.normal i
  refine ⟨u, hr, he, ?_, ?_⟩
  · intro i m
    rw [(jet i).first]
  · intro m n
    rw [(jet D.regularIndex).second D.infinitesimalAction (fun _ _ => D.diff_eq ..) D.mixed, D.prescribedHessian_apply]

end Yamabe.Monopole.NormalTube.Model

/-!
Construct θ by pairing the differential of the foot with a moving
tangent vector. Use two independent extensions: the foot and vector.
-/

namespace Yamabe.Monopole.NormalTube.Model

variable {G L E ι : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (D : Model G L E ι)

/-- Infinitesimal action of a symmetry curve (e.g. phase rotation). -/
@[expose] public def Generator (I : E → E) : Prop :=
  ∃ S : ℝ → D.Symmetry, (∀ y, (S 0).u y = y) ∧
    ∀ y, HasDerivAt (fun t => (S t).u y) (I y) 0

public structure GaugeOneForm (θ : E → E →L[ℝ] ℝ) : Prop extends Regular θ where
  equation (S : D.Symmetry) (y n : E) : θ (S.u y) (S.u n) = S.s * θ y n
  normal (I : E → E) (hI : D.Generator I)
    (hx : D.infinitesimalAction (D.grade D.regularIndex) (D.basepoint D.regularIndex) = I (D.basepoint D.regularIndex)) :
    D.OnNormal D.regularIndex (fun y => ∀ T,
      θ y (D.infinitesimalAction T y - I y) = ⟪D.lieProjection (D.grade D.regularIndex), T - D.grade D.regularIndex⟫)

private theorem Symmetry.isometry_inner {D : Model G L E ι} (S : D.Symmetry) (a b : E) :
    ⟪S.u a, S.u b⟫ = ⟪a, b⟫ := by
  let f : E →ₗᵢ[ℝ] E := ⟨S.u.toLinearMap, fun x => by simpa using S.iso.dist_eq x 0⟩
  exact f.inner_map_map a b

private structure TangentDual (y : E) (q : L) (w : E) : Prop where
  tangent : w ∈ D.action.tangent y
  pair (T : L) : ⟪w, D.infinitesimalAction T y⟫ = ⟪D.lieProjection q, T⟫

variable {D} {y w : E} {q : L}

private theorem TangentDual.unique (h : D.TangentDual y q w) {w' : E} (h' : D.TangentDual y q w') :
    w = w' := by
  obtain ⟨T, hT⟩ := Submodule.sub_mem _ h.tangent h'.tangent
  change D.action.differential y T = _ at hT
  rw [D.diff_eq] at hT
  apply sub_eq_zero.mp
  have he : ⟪w - w', D.infinitesimalAction T y⟫ = 0 := by
    rw [inner_sub_left, h.pair, h'.pair, sub_self]
  rw [hT, inner_self_eq_zero] at he
  exact he

private theorem TangentDual.map (h : D.TangentDual y q w) (S : D.Symmetry) :
    D.TangentDual (S.u y) (S.s • S.v q) (S.s • S.u w) := by
  constructor
  · obtain ⟨T, hT⟩ := h.tangent
    change D.action.differential y T = _ at hT
    apply Submodule.smul_mem
    refine ⟨S.v T, ?_⟩
    change D.action.differential _ _ = _
    rw [D.diff_eq, S.act, ← D.diff_eq, hT]
  · intro T
    obtain ⟨T, rfl⟩ := S.surj T
    rw [S.act, map_smul, S.part, real_inner_smul_left, real_inner_smul_left,
      S.inner, S.isometry_inner, h.pair]

private theorem TangentDual.gauge (h : D.TangentDual y q w) (g : G) :
    D.TangentDual (D.action.act g y) (D.ad g q) (D.action.act g w) := by
  simpa only [Model.gauge, one_smul] using h.map (D.gauge g)

variable [CompactSpace G] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ E] [Finite ι] [Nonempty ι] [DecidableEq ι]

variable (D)

omit [CompactSpace G] [IsTopologicalGroup G] [Finite ι] [Nonempty ι] [DecidableEq ι] in
private theorem dual_exists : ∃ w, D.TangentDual (D.basepoint D.regularIndex)
    (D.grade D.regularIndex) w := by
  let F := D.action.differential (D.basepoint D.regularIndex)
  let P := (ContinuousLinearMap.adjoint F).comp F
  have hP : Injective P := by
    rw [injective_iff_map_eq_zero]
    intro T hT
    have h0 : ⟪F T, F T⟫ = 0 := by
      rw [← F.adjoint_inner_left]
      change ⟪P T, T⟫ = 0
      rw [hT, inner_zero_left]
    apply D.free
    simp only [← D.diff_eq]
    rw [show D.action.differential (D.basepoint D.regularIndex) = F from rfl, map_zero]
    exact inner_self_eq_zero.mp h0
  obtain ⟨T, hT⟩ := LinearMap.surjective_of_injective (f := P.toLinearMap) hP
    (D.lieProjection (D.grade D.regularIndex))
  refine ⟨F T, ⟨T, rfl⟩, fun U => ?_⟩
  rw [← D.diff_eq, ← hT]
  exact (F.adjoint_inner_left U _).symm

private structure Weight (v : E → E) : Prop extends Regular v where
  equation (S : D.Symmetry) (y : E) : v (S.u y) = S.s • S.u (v y)
  normal : D.OnNormal D.regularIndex (fun y => D.TangentDual (D.basepoint D.regularIndex) (D.grade D.regularIndex) (v y))

private theorem weight_exists : ∃ v, D.Weight v := by
  obtain ⟨w, hw⟩ := dual_exists D
  let f : ι → G → E → E := fun i g _ => if i = D.regularIndex then D.action.act g w else 0
  have eqn (S : D.Symmetry) (i g j h) (hc : TransportsOrbit S i g j h) (y : E) :
      f j h (S.u y) = S.s • S.u (f i g y) := by
    by_cases hi : i = D.regularIndex
    · have hj := hc.reg.mp hi
      subst i j
      simp only [f, ite_true]
      apply (hw.gauge h).unique
      rw [hc.grade, ← hc.point]
      exact (hw.gauge g).map S
    · simp [f, hi, hc.reg.not.mp hi]
  have smooth (i : ι) (g : G) : ContDiff ℝ ∞ (fun z : L × E => f i (D.action.exp z.1 * g) z.2) := by
    by_cases hi : i = D.regularIndex
    · simp only [f, hi, ite_true, D.action.act_mul]
      exact (D.action.smooth.comp contDiff_fst).clm_apply contDiff_const
    · simp only [f, hi, ite_false]
      exact contDiff_const
  obtain ⟨v, hr, he, hu⟩ := D.extend f (fun S => S.s • S.u)
    (fun a => one_smul ℝ a) eqn smooth
  refine ⟨v, hr, he, ?_⟩
  unfold OnNormal
  filter_upwards [hu.normal D.regularIndex] with y hy hn
  rw [hy hn]
  simpa only [f, ite_true, D.action.act_one] using hw

private structure ExtendsOrbitProjection (u : E → E) : Prop extends Regular u where
  equation (S : D.Symmetry) (y : E) : u (S.u y) = S.u (u y)
  normal : D.OnNormal D.regularIndex (fun y => u y = D.basepoint D.regularIndex)

omit [FiniteDimensional ℝ L] [DecidableEq ι] in
private theorem exists_orbitProjection_extension : ∃ u, D.ExtendsOrbitProjection u := by
  let f : ι → G → E → E := fun i g _ => D.action.act g (D.basepoint i)
  have smooth (i : ι) (g : G) : ContDiff ℝ ∞ (fun z : L × E => f i (D.action.exp z.1 * g) z.2) := by
    simp only [f, D.action.act_mul]
    exact (D.action.smooth.comp contDiff_fst).clm_apply contDiff_const
  obtain ⟨u, hr, he, hu⟩ := D.extend f (fun S => S.u)
    (fun _ => rfl) (fun _ _ _ _ _ hc _ => hc.point.symm) smooth
  refine ⟨u, hr, he, ?_⟩
  simpa only [OnNormal, f, D.action.act_one] using hu.normal D.regularIndex

omit [CompactSpace G] [IsTopologicalGroup G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ E]
    [Finite ι] [Nonempty ι] [DecidableEq ι] in
private theorem generator_act (T : L) : D.Generator (D.infinitesimalAction T) := by
  refine ⟨fun t => D.gauge (D.action.exp (t • T)), ?_, ?_⟩
  · intro y
    change D.action.act _ y = y
    rw [zero_smul, D.action.exp_zero, D.action.act_one]
  · intro y
    simpa only [zero_smul, D.action.exp_zero, D.action.act_one, D.diff_eq] using!
      D.action.hasDerivAt_flow y T 0

variable {D} {u : E → E}

omit [CompactSpace G] [IsTopologicalGroup G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ E]
    [Finite ι] [Nonempty ι] [DecidableEq ι] in
private theorem ExtendsOrbitProjection.infinitesimal (hu : D.ExtendsOrbitProjection u)
    {I : E → E} (hI : D.Generator I)
    (y : E) : fderiv ℝ u y (I y) = I (u y) := by
  obtain ⟨S, h0, hd⟩ := hI
  have h := (hu.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (hd y)
  simp only [comp_def, hu.equation, h0] at h
  exact h.unique (hd (u y))

omit [CompactSpace G] [IsTopologicalGroup G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ E]
    [Finite ι] [Nonempty ι] [DecidableEq ι] in
private theorem ExtendsOrbitProjection.equation_deriv (hu : D.ExtendsOrbitProjection u)
    (S : D.Symmetry) (y n : E) :
    fderiv ℝ u (S.u y) (S.u n) = S.u (fderiv ℝ u y n) := by
  have diff := hu.smooth.differentiable (by simp)
  have h := (diff _).hasFDerivAt.comp y S.u.hasFDerivAt
  rw [show u ∘ S.u = S.u ∘ u from funext (hu.equation S)] at h
  exact DFunLike.congr_fun
    (h.unique (S.u.hasFDerivAt.comp y (diff _).hasFDerivAt)) n

variable (D)

public theorem exists_gaugeOneForm : ∃ θ, D.GaugeOneForm θ := by
  obtain ⟨u, hu⟩ := exists_orbitProjection_extension D
  obtain ⟨v, hv⟩ := weight_exists D
  let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let θ := fun y => (b (v y)).comp (fderiv ℝ u y)
  have app (y n : E) : θ y n = ⟪v y, fderiv ℝ u y n⟫ := rfl
  refine ⟨θ, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (b.contDiff.comp hv.smooth).clm_comp (hu.smooth.fderiv_right (by simp))
  · apply HasCompactSupport.of_support_subset_isCompact hv.compact
    intro y hy
    apply subset_closure
    intro hz
    apply hy
    ext n
    rw [app, hz, inner_zero_left]; rfl
  · intro S y n
    rw [app, app, hu.equation_deriv, hv.equation, real_inner_smul_left, S.isometry_inner]
  · intro I hI hx
    unfold OnNormal
    filter_upwards [hu.normal, hv.normal] with y h1 h2 hn T
    rw [app, map_sub, hu.infinitesimal hI, hu.infinitesimal (generator_act D T),
      h1 hn, ← hx, inner_sub_right, (h2 hn).pair, (h2 hn).pair, inner_sub_right]

end Yamabe.Monopole.NormalTube.Model

end

end OAI
