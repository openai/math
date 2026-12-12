module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# An abstract parametrix method for elliptic operators

Let `D` be a symmetric operator on a pre-Hilbert space `E`. Think smooth sections on a
compact manifold with L² inner product and an elliptic Dirac-type operator. This file
gives a criterion to split E as ker D ⊕ image D with ker D finite-dimensional.

Our strategy bypasses completions, Sobolev spaces and difference quotients. There are
two hypotheses, bundled here as `Detection D id`:
* Weak solutions represented by bounded linear functionals already arise from elements
  of E. The equation tested is F ∘ (D + c Id) = ⟪x,-⟫.
* Weakly null nets with enough graph norms bounded are norm-null.

From these: the resolvent at i exists on E (use Hahn-Banach to produce weak solutions
and then regularity). Smoothing a putative net of approximate kernel vectors via this
resolvent would contradict the second hypothesis. This gives coercivity off a
finite-dimensional kernel. Solvability then follows, again by Hahn-Banach and regularity.

We prove both local hypotheses under one common packet criterion. Use families of test
vectors s_k (“packets”) indexed by frequency w_k. Think high frequency exponentials
times smooth amplitudes. Key ellipticity property: w s = D t + r for further packet
families t, r. Thus packet coefficients of weak solutions have rapid decay, and those
of vectors with graph bounds have corresponding polynomial decay.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Module Module.End Filter Topology
open scoped ComplexConjugate ComplexInnerProductSpace
open Complex (I)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def GraphBound (D : End ℂ E) (m : ℕ) (x : E) : Prop :=
  ∀ j : ℕ, j ≤ m → ‖(D ^ j) x‖ ≤ 1

lemma GraphBound.mono {D : End ℂ E} {m n : ℕ} {x : E} (h : GraphBound D m x) (le : n ≤ m) :
    GraphBound D n x :=
  fun j hj ↦ h j (hj.trans le)

lemma GraphBound.norm_le {D : End ℂ E} {m : ℕ} {x : E} (h : GraphBound D m x) : ‖x‖ ≤ 1 := by
  simpa only [pow_zero, one_apply] using h 0 (Nat.zero_le _)

/-- The two hypotheses of this method, localized via a test operator A. -/
structure Detection (D : End ℂ E) (A : E → E) : Prop where
  regular (F : E →L[ℂ] ℂ) (c : ℂ) (x : E)
    (h : ∀ y, F (D y + c • y) = ⟪x, y⟫) : ∃ z, ∀ y, F (A y) = ⟪z, y⟫
  compact : ∃ m : ℕ, ∀ (J : Type u) (l : Filter J) (v : J → E),
    (∀ j, GraphBound D m (v j)) →
    (∀ x, Tendsto (fun j ↦ ⟪v j, x⟫) l (𝓝 0)) →
    Tendsto (fun j ↦ ⟪v j, A (v j)⟫) l (𝓝 0)

namespace Detection

variable {D : End ℂ E}

lemma zero : Detection D (fun _ ↦ 0) where
  regular _ _ _ _ := ⟨0, by simp⟩
  compact := ⟨0, fun _ _ _ _ _ ↦ by simp [tendsto_const_nhds]⟩

lemma add {A B : E → E} (ha : Detection D A) (hb : Detection D B) :
    Detection D (fun x ↦ A x + B x) where
  regular F c x h := by
    obtain ⟨a, ha⟩ := ha.regular F c x h
    obtain ⟨b, hb⟩ := hb.regular F c x h
    exact ⟨a + b, fun y ↦ by rw [map_add, ha, hb, inner_add_left]⟩
  compact := by
    obtain ⟨m, ha⟩ := ha.compact
    obtain ⟨n, hb⟩ := hb.compact
    refine ⟨max m n, fun J l v hv hw ↦ ?_⟩
    have ta := ha J l v (fun j ↦ (hv j).mono (le_max_left ..)) hw
    have tb := hb J l v (fun j ↦ (hv j).mono (le_max_right ..)) hw
    simpa only [inner_add_right, add_zero] using ta.add tb

lemma sum {α : Type*} (s : Finset α) (A : α → E → E) (h : ∀ i, Detection D (A i)) :
    Detection D (fun x ↦ ∑ i ∈ s, A i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (D := D))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-! ### Weak solvability -/

private lemma factor_functional (T : End ℂ E) (f : E →ₗ[ℂ] ℂ) (C : ℝ)
    (h : ∀ x, ‖f x‖ ≤ C * ‖T x‖) :
    ∃ F : E →L[ℂ] ℂ, ∀ x, F (T x) = f x := by
  have hh : T.ker ≤ f.ker := by
    intro x hx
    have q := h x
    rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] at q
    exact norm_le_zero_iff.mp q
  let g : T.range →ₗ[ℂ] ℂ :=
    T.ker.liftQ f hh ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  have hg (x : E) (hx : T x ∈ T.range) : g ⟨T x, hx⟩ = f x := by
    change T.ker.liftQ f hh (T.quotKerEquivRange.symm _) = _
    rw [T.quotKerEquivRange_symm_apply_image]
    rfl
  have bd (x : T.range) : ‖g x‖ ≤ C * ‖x‖ := by
    rcases x with ⟨_, x, rfl⟩
    erw [hg]
    exact h x
  obtain ⟨F, hF, -⟩ := exists_extension_norm_eq T.range (g.mkContinuous C bd)
  exact ⟨F, fun x ↦ (hF (T.rangeRestrict x)).trans (hg x _)⟩

variable (HD : Detection D id) (hD : LinearMap.IsSymmetric D)
include HD hD

lemma solve (c : ℂ) (x : E) (C : ℝ)
    (h : ∀ y, ‖⟪x, y⟫‖ ≤ C * ‖D y + c • y‖) :
    ∃ z : E, D z + conj c • z = x := by
  obtain ⟨F, hF⟩ := factor_functional (D + c • 1) (innerₛₗ ℂ x) C h
  change ∀ y, F (D y + c • y) = ⟪x, y⟫ at hF
  obtain ⟨z, hz⟩ := HD.regular F c x hF
  change ∀ y, F y = ⟪z, y⟫ at hz
  refine ⟨z, ext_inner_right ℂ fun y ↦ ?_⟩
  rw [← hF, hz, inner_add_left, inner_add_right, hD z, inner_smul_left, inner_smul_right,
    starRingEnd_self_apply]

omit HD in
private lemma shift_bounds (c : ℂ) (hc : ‖c‖ = 1) (hc' : c.re = 0) (x : E) :
    ‖x‖ ≤ ‖D x + c • x‖ ∧ ‖D x‖ ≤ ‖D x + c • x‖ := by
  have hx : (⟪D x, x⟫).im = 0 := hD.im_inner_apply_self x
  have hs := norm_add_sq (𝕜 := ℂ) (D x) (c • x)
  rw [inner_smul_right, RCLike.re_to_complex, Complex.mul_re, hx, hc', norm_smul, hc] at hs
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;> rw [hs] <;> nlinarith

lemma shift_smooth (m : ℕ) (x : E) (hx : GraphBound D m x) :
    ∃ z, GraphBound D (m+1) z ∧ ‖D z‖ ≤ ‖D x‖ ∧ ‖z - x‖ ≤ ‖D x‖ := by
  obtain ⟨z, hz⟩ := solve HD hD (-I) (I • x) ‖I • x‖ fun y ↦
    (norm_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
      (shift_bounds hD _ (by simp) (by simp) y).1 (norm_nonneg _)
  rw [map_neg, Complex.conj_I, neg_neg] at hz
  have bd (j : ℕ) :
      ‖(D ^ j) z‖ ≤ ‖(D ^ j) x‖ ∧ ‖(D ^ (j+1)) z‖ ≤ ‖(D ^ j) x‖ := by
    have h := congrArg (D ^ j) hz
    rw [map_add, ← mul_apply, ← pow_succ, pow_succ', mul_apply, map_smul, map_smul] at h
    have q := shift_bounds hD I Complex.norm_I Complex.I_re ((D ^ j) z)
    rw [h, norm_smul, Complex.norm_I, one_mul] at q
    rw [pow_succ', mul_apply]
    exact q
  have q : ‖D z‖ ≤ ‖D x‖ := by simpa only [pow_one] using (bd 1).1
  refine ⟨z, ?_, q, ?_⟩
  · intro j hj
    cases j with
    | zero => exact (bd 0).1.trans (hx 0 (Nat.zero_le _))
    | succ j => exact (bd j).2.trans (hx j (Nat.le_of_succ_le_succ hj))
  · have t : D z = I • (x - z) := by rw [smul_sub, ← hz, add_sub_cancel_right]
    rw [t, norm_smul, Complex.norm_I, one_mul, norm_sub_rev] at q
    exact q

/-! ### Weak limits and approximate kernel vectors -/

omit HD hD in
private lemma weak_limit {J : Type*} (l : Ultrafilter J) (v : J → E)
    (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ F : E →L[ℂ] ℂ, ∀ x, Tendsto (fun j ↦ ⟪v j, x⟫) l (𝓝 (F x)) := by
  have ex (x : E) : ∃ z : ℂ, ‖z‖ ≤ ‖x‖ ∧ Tendsto (fun j ↦ ⟪v j, x⟫) l (𝓝 z) := by
    have hh : ∀ᶠ j in (l : Filter J), ⟪v j, x⟫ ∈ Metric.closedBall 0 ‖x‖ := by
      refine .of_forall fun j ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg x) (hv j))
    obtain ⟨z, hz, ht⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds
      (l.map (fun j ↦ ⟪v j, x⟫)) (le_principal_iff.mpr hh)
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact ⟨z, hz, ht⟩
  choose f hf ht using ex
  let F : E →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := fun x y ↦ tendsto_nhds_unique (ht _) (by
        simpa only [inner_add_right] using (ht x).add (ht y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (ht _) (by
        simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using (ht x).const_mul c) }
  exact ⟨F.mkContinuous 1 (fun x ↦ by rw [one_mul]; exact hf x), ht⟩

lemma weak_null {J : Type*} (l : Ultrafilter J) (v : J → E)
    (hv : ∀ j, ‖v j‖ ≤ 1)
    (hd : Tendsto (fun j ↦ D (v j)) l (𝓝 0))
    (hk : ∀ x, D x = 0 → Tendsto (fun j ↦ ⟪v j, x⟫) l (𝓝 0)) :
    ∀ x, Tendsto (fun j ↦ ⟪v j, x⟫) l (𝓝 0) := by
  obtain ⟨F, ht⟩ := weak_limit l v hv
  have eq (x : E) : F (D x) = 0 := by
    apply tendsto_nhds_unique (ht (D x))
    simpa only [hD _ x, inner_zero_left] using
      hd.inner (𝕜 := ℂ) (tendsto_const_nhds (x := x))
  obtain ⟨z, hz⟩ := HD.regular F 0 0 (by simp [eq])
  change ∀ x, F x = ⟪z, x⟫ at hz
  have dz : D z = 0 := ext_inner_right ℂ fun y ↦ by
    rw [hD z, ← hz, eq, inner_zero_left]
  have zz := tendsto_nhds_unique (ht z) (hk z dz)
  rw [hz, inner_self_eq_zero] at zz
  intro x
  simpa only [hz, zz, inner_zero_left] using ht x

lemma strong_null {J : Type u} (l : Ultrafilter J) (v : J → E)
    (hv : ∀ j, ‖v j‖ ≤ 1)
    (hd : Tendsto (fun j ↦ D (v j)) l (𝓝 0))
    (hk : ∀ x, D x = 0 → Tendsto (fun j ↦ ⟪v j, x⟫) l (𝓝 0)) :
    Tendsto v l (𝓝 0) := by
  obtain ⟨n, h⟩ := HD.compact
  suffices ∀ m ≤ n, ∀ w : J → E,
      (∀ j, GraphBound D m (w j)) →
      Tendsto (fun j ↦ D (w j)) l (𝓝 0) →
      (∀ x, Tendsto (fun j ↦ ⟪w j, x⟫) l (𝓝 0)) →
      Tendsto w l (𝓝 0) by
    refine this 0 (Nat.zero_le n) v ?_ hd (weak_null HD hD l v hv hd hk)
    intro j a ha
    rw [Nat.eq_zero_of_le_zero ha, pow_zero, one_apply]
    exact hv j
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    intro w hw _ hw'
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (h J l w hw hw').norm.sqrt
    simpa only [id_eq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      Real.norm_eq_abs, abs_norm, Real.sqrt_sq (norm_nonneg _), norm_zero, Real.sqrt_zero] using ht
  | of_succ m _ ih =>
    intro w hw dw hw'
    choose z hz dz ez using fun j ↦ shift_smooth HD hD m (w j) (hw j)
    have ht := tendsto_zero_iff_norm_tendsto_zero.mp dw
    have he : Tendsto (fun j ↦ z j - w j) l (𝓝 0) := squeeze_zero_norm ez ht
    have hz' (x : E) : Tendsto (fun j ↦ ⟪z j, x⟫) l (𝓝 0) := by
      have hi := he.inner (𝕜 := ℂ) (tendsto_const_nhds (x := x))
      simpa only [inner_sub_left, sub_add_cancel, inner_zero_left, add_zero] using hi.add (hw' x)
    have hz0 := ih z hz (squeeze_zero_norm dz ht) hz'
    simpa only [sub_sub_cancel, sub_zero] using hz0.sub he

/-! ### Coercivity and splitting -/

private lemma obstruction :
    ∃ U : Submodule ℂ E, U ≤ D.ker ∧ FiniteDimensional ℂ U ∧
      ∃ ε > (0 : ℝ), ∀ x ∈ Uᗮ, ‖x‖ = 1 → ε ≤ ‖D x‖ := by
  classical
  by_contra! hf
  let J := ℕ × Finset D.ker
  let l := Ultrafilter.of (atTop : Filter J)
  have hl : (l : Filter J) ≤ atTop := Ultrafilter.of_le _
  have ex (j : J) :
      ∃ v : E, ‖v‖ = 1 ∧ ‖D v‖ ≤ 1 / (j.1+1 : ℝ) ∧ ∀ x ∈ j.2, ⟪v, x.val⟫ = 0 := by
    let s : Set E := Subtype.val '' (j.2 : Set D.ker)
    let U := Submodule.span ℂ s
    have le : U ≤ D.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have fd : FiniteDimensional ℂ U :=
      .span_of_finite ℂ (j.2.finite_toSet.image _)
    obtain ⟨v, orth, hv, hd⟩ := hf U le fd (1 / (j.1+1 : ℝ)) (by positivity)
    refine ⟨v, hv, hd.le, fun x hx ↦ inner_eq_zero_symm.mp ?_⟩
    exact (U.mem_orthogonal v).mp orth _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  choose v hv hd hk using ex
  have tz : Tendsto v l (𝓝 0) := by
    apply strong_null HD hD l v (fun j ↦ (hv j).le)
    · have tf : Tendsto (fun j : J ↦ j.1) l atTop := by
        refine tendsto_atTop.2 fun n ↦ hl ?_
        exact (eventually_ge_atTop (α := J) (n, ∅)).mono fun _ h ↦ h.1
      exact squeeze_zero_norm hd (tendsto_one_div_add_atTop_nhds_zero_nat.comp tf)
    · intro x hx
      let y : D.ker := ⟨x, hx⟩
      refine tendsto_const_nhds.congr' (hl ?_)
      exact (eventually_ge_atTop (α := J) (0, {y})).mono fun j h ↦
        (hk j y (h.2 (Finset.mem_singleton_self y))).symm
  have tv : Tendsto (fun _ : J ↦ (1 : ℝ)) l (𝓝 0) := by
    simpa only [hv, norm_zero] using tz.norm
  exact zero_ne_one (tendsto_nhds_unique tv tendsto_const_nhds)

lemma coercive :
    FiniteDimensional ℂ D.ker ∧
      ∃ C : ℝ, ∀ x ∈ D.kerᗮ, ‖x‖ ≤ C * ‖D x‖ := by
  obtain ⟨U, hu, fd, ε, pos, hp⟩ := obstruction HD hD
  have bd (x : E) (hx : x ∈ Uᗮ) : ‖x‖ ≤ ε⁻¹ * ‖D x‖ := by
    rcases eq_or_ne x 0 with rfl|hne
    · rw [map_zero, norm_zero, mul_zero]
    let c := (‖x‖ : ℂ)⁻¹
    have hc : ‖c‖ = ‖x‖⁻¹ := by simp [c]
    have he := hp (c • x) (Uᗮ.smul_mem c hx) (by
      rw [norm_smul, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)])
    rw [map_smul, norm_smul, hc, le_inv_mul_iff₀ (norm_pos_iff.mpr hne)] at he
    rwa [le_inv_mul_iff₀ pos, mul_comm]
  have eq : U = D.ker := by
    refine le_antisymm hu (fun x hx ↦ ?_)
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := U) x
    have dy : D y = 0 := hu hy
    rw [LinearMap.mem_ker, map_add, dy, zero_add] at hx
    have he := bd z hz
    rw [hx, norm_zero, mul_zero, norm_le_zero_iff] at he
    rwa [he, add_zero]
  rw [← eq]
  exact ⟨fd, ε⁻¹, bd⟩

lemma range_eq : D.range = D.kerᗮ := by
  obtain ⟨fd, C, bd⟩ := coercive HD hD
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact (D.ker.mem_orthogonal _).mpr fun y hy ↦ by
      rw [← hD y, LinearMap.mem_ker.mp hy, inner_zero_left]
  intro x hx
  have h (y : E) : ‖⟪x, y⟫‖ ≤ ‖x‖ * C * ‖D y + (0 : ℂ) • y‖ := by
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := D.ker) y
    have hz' : ⟪x, z⟫ = 0 := inner_eq_zero_symm.mp ((D.ker.mem_orthogonal _).mp hx z hz)
    rw [zero_smul, add_zero, map_add, LinearMap.mem_ker.mp hz, zero_add, inner_add_right, hz',
      zero_add, mul_assoc]
    exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (bd w hw) (norm_nonneg x))
  obtain ⟨z, hz⟩ := solve HD hD 0 x (‖x‖ * C) h
  rw [map_zero, zero_smul, add_zero] at hz
  exact ⟨z, hz⟩

theorem splitting :
    FiniteDimensional ℂ D.ker ∧ IsCompl D.ker D.range := by
  have fd := (coercive HD hD).1
  refine ⟨fd, ?_⟩
  rw [range_eq HD hD]
  exact D.ker.isCompl_orthogonal

end Detection

/-! ### Wave packet estimates -/

variable {K : Type*}

/-- Rapid decay with respect to frequency. -/
def Rapid (w : K → ℝ) (a : K → ℂ) : Prop :=
  ∀ n : ℕ, ∃ C, ∀ k, w k ^ n * ‖a k‖ ≤ C

lemma Rapid.conj {w : K → ℝ} {a : K → ℂ} (h : Rapid w a) :
    Rapid w (fun k ↦ conj (a k)) := by
  intro n
  obtain ⟨C, h⟩ := h n
  exact ⟨C, fun k ↦ by rw [Complex.norm_conj]; exact h k⟩

/-- Packet predicate with the key expansion property. Each “packet” here is a
family indexed by the frequencies. -/
structure PacketTest (D : End ℂ E) (w : K → ℝ) (P : (K → E) → Prop) : Prop where
  pos (k : K) : 0 < w k
  summable : ∃ n : ℕ, Summable (fun k ↦ (w k ^ n)⁻¹)
  bounded (s : K → E) : P s → ∃ C, ∀ k, ‖s k‖ ≤ C
  expand (s : K → E) : P s → ∃ t r, P t ∧ P r ∧ ∀ k, (w k : ℂ) • s k = D (t k) + r k

namespace PacketTest

variable {D : End ℂ E} {w : K → ℝ} {P : (K → E) → Prop}

lemma estimate (hp : PacketTest D w P) {s : K → E} (hs : P s)
    (n : ℕ) (b : ℕ → ℝ) :
    ∃ C : ℝ, ∀ F : E →ₗ[ℂ] ℂ,
      (∀ j ≤ n, ∀ y, ‖F ((D ^ j) y)‖ ≤ b j * ‖y‖) →
      ∀ k, w k ^ n * ‖F (s k)‖ ≤ C := by
  induction n generalizing b s with
  | zero =>
    obtain ⟨C, h⟩ := hp.bounded _ hs
    refine ⟨|b 0| * C, fun F hf k ↦ ?_⟩
    have h0 := hf 0 le_rfl (s k)
    rw [pow_zero, one_apply] at h0
    rw [pow_zero, one_mul]
    exact h0.trans <| mul_le_mul (le_abs_self _) (h k) (norm_nonneg _) (abs_nonneg _)
  | succ n ih =>
    obtain ⟨t, r, ht, hr, he⟩ := hp.expand _ hs
    obtain ⟨A, ha⟩ := ih ht (fun j ↦ b (j+1))
    obtain ⟨B, hb⟩ := ih hr b
    refine ⟨A+B, fun F hf k ↦ ?_⟩
    have h : w k * ‖F (s k)‖ ≤ ‖F (D (t k))‖ + ‖F (r k)‖ := by
      have q := norm_add_le (F (D (t k))) (F (r k))
      rwa [← map_add, ← he, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp.pos k).le] at q
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg (hp.pos k).le _)).trans ?_
    rw [mul_add]
    refine add_le_add (ha (F ∘ₗ D) ?_ k) (hb F (fun j hj ↦ hf j (Nat.le_succ_of_le hj)) k)
    intro j hj y
    rw [LinearMap.comp_apply, ← mul_apply, ← pow_succ']
    exact hf _ (Nat.succ_le_succ hj) y

variable (hp : PacketTest D w P) (hD : LinearMap.IsSymmetric D)
include hp hD

lemma graph_estimate {s : K → E} (hs : P s) (n : ℕ) :
    ∃ C : ℝ, ∀ x, GraphBound D n x → ∀ k, ‖⟪x, s k⟫‖ ≤ (w k ^ n)⁻¹ * C := by
  obtain ⟨C, h⟩ := hp.estimate hs n (fun _ ↦ 1)
  refine ⟨C, fun x hx k ↦ (le_inv_mul_iff₀ (pow_pos (hp.pos k) _)).mpr ?_⟩
  refine h (innerₛₗ ℂ x) ?_ k
  intro j hj y
  change ‖⟪x, (D ^ j) y⟫‖ ≤ _
  rw [← hD.pow j x]
  exact (norm_inner_le_norm ..).trans <| mul_le_mul_of_nonneg_right (hx j hj) (norm_nonneg _)

lemma rapid_inner {s : K → E} (hs : P s) (x : E) :
    Rapid w (fun k ↦ ⟪s k, x⟫) := by
  intro n
  obtain ⟨C, h⟩ := hp.estimate hs n (fun j ↦ ‖(D ^ j) x‖)
  refine ⟨C, fun k ↦ ?_⟩
  rw [norm_inner_symm]
  refine h (innerₛₗ ℂ x) ?_ k
  intro j _ y
  change ‖⟪x, (D ^ j) y⟫‖ ≤ _
  rw [← hD.pow j x]
  exact norm_inner_le_norm ..

lemma rapid_weak {s : K → E} (hs : P s)
    (F : E →L[ℂ] ℂ) (c : ℂ) (x : E)
    (h : ∀ y, F (D y + c • y) = ⟪x, y⟫) :
    Rapid w (fun k ↦ F (s k)) := by
  have ex (j : ℕ) : ∃ G : E →L[ℂ] ℂ, ∀ y, F ((D ^ j) y) = G y := by
    induction j with
    | zero => exact ⟨F, fun y ↦ by rw [pow_zero, one_apply]⟩
    | succ j ih =>
      obtain ⟨G, hg⟩ := ih
      refine ⟨innerSL ℂ ((D ^ j) x) - c • G, fun y ↦ ?_⟩
      change F ((D ^ (j+1)) y) = ⟪(D ^ j) x, y⟫ - c • G y
      rw [← hg, ← map_smul, eq_sub_iff_add_eq, ← map_add, pow_succ', mul_apply, h,
        hD.pow j x y]
  choose G hG using ex
  intro n
  obtain ⟨C, hc⟩ := hp.estimate hs n (fun j ↦ ‖G j‖)
  refine ⟨C, hc F.toLinearMap ?_⟩
  intro j _ y
  change ‖F ((D ^ j) y)‖ ≤ _
  rw [hG]
  exact (G j).le_opNorm y

/-- Packet criterion: if a test operator has an expansion in packets (typically
Fourier reconstruction on a chart), and its analysis packet synthesizes rapidly
decaying coefficients, then both local hypotheses hold. -/
theorem detection (A : E → E) {p q : K → E} (pp : P p) (pq : P q)
    (reconstruct : ∀ y, HasSum (fun k ↦ ⟪p k, y⟫ • q k) (A y))
    (synth : ∀ a, Rapid w a → Summable (fun k ↦ a k • p k)) :
    Detection D A where
  regular F c x h := by
    obtain ⟨z, hz⟩ := synth _ (hp.rapid_weak hD pq F c x h).conj
    refine ⟨z, fun y ↦ ?_⟩
    have hs := ((innerSL ℂ y).hasSum hz).map (starRingEnd ℂ) Complex.continuous_conj
    change HasSum (fun k ↦ conj ⟪y, conj (F (q k)) • p k⟫) (conj ⟪y, z⟫) at hs
    rw [inner_conj_symm] at hs
    refine (F.hasSum (reconstruct y)).unique (hs.congr_fun (fun k ↦ ?_))
    rw [inner_conj_symm, inner_smul_left, starRingEnd_self_apply, map_smul, smul_eq_mul, mul_comm]
  compact := by
    obtain ⟨m, hm⟩ := hp.summable
    obtain ⟨C, hc⟩ := hp.graph_estimate hD pq m
    obtain ⟨B, hb⟩ := hp.bounded _ pp
    refine ⟨m, fun J l v hv hw ↦ ?_⟩
    let f (j : J) (k : K) := ⟪v j, ⟪p k, v j⟫ • q k⟫
    have he (j : J) : ∑' k, f j k = ⟪v j, A (v j)⟫ :=
      ((innerSL ℂ (v j)).hasSum (reconstruct (v j))).tsum_eq
    simp_rw [← he]
    rw [show (0 : ℂ) = ∑' _k : K, (0 : ℂ) by rw [tsum_zero]]
    refine tendsto_tsum_of_dominated_convergence (f := f) ((hm.mul_right C).mul_left B) ?_ ?_
    · intro k
      have tx : Tendsto (fun j ↦ conj ⟪v j, p k⟫) l (𝓝 (conj 0)) :=
        (Complex.continuous_conj.tendsto _).comp (hw (p k))
      simpa only [f, inner_smul_right, inner_conj_symm, mul_zero] using tx.mul (hw (q k))
    · refine .of_forall (fun j k ↦ ?_)
      have t : ‖⟪p k, v j⟫‖ ≤ B :=
        (norm_inner_le_norm ..).trans <|
          (mul_le_of_le_one_right (norm_nonneg _) (hv j).norm_le).trans (hb k)
      unfold f
      rw [inner_smul_right, norm_mul]
      exact mul_le_mul t (hc _ (hv j) k) (norm_nonneg _) ((norm_nonneg _).trans t)

end PacketTest
end OAI.NumberTheory.Transcendence.Analytic.Kahler
