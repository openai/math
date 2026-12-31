module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import OAI.NumberTheory.Langlands.AddCharacter

/-!
# A multiplier calculus for the Whittaker estimates

For a family of scalar functionals depending on some parameter, we say that a weight
can be "absorbed" if its effect on the functional can be paid by enlarging compact
sets of vectors to other compact sets. Such weights can be multiplied.

Also, archimedean differentiation criterion for absorbing a weight.
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.MGL.TW

variable {V X : Type} [TopologicalSpace V]

def Boost (W : X → V → ℂ) (a : X → ℝ) : Prop :=
  ∀ S : Set V, IsCompact S → ∃ T : Set V, IsCompact T ∧
    ∀ x, ∀ v ∈ S, ∃ v' ∈ T, ‖W x v‖ * a x ≤ ‖W x v'‖

namespace Boost

variable {W : X → V → ℂ} {a b : X → ℝ}

theorem one (W : X → V → ℂ) : Boost W (fun _ => 1) :=
  fun _ hs => ⟨_, hs, fun _ v hv => ⟨v, hv, by simp⟩⟩

theorem mono (ha : Boost W a)
    (hle : ∀ x v, W x v ≠ 0 → b x ≤ a x) : Boost W b := by
  intro S hs
  obtain ⟨T, ht, h⟩ := ha S hs
  refine ⟨T, ht, fun x v hv => ?_⟩
  obtain ⟨w, hw, he⟩ := h x v hv
  refine ⟨w, hw, le_trans ?_ he⟩
  by_cases hz : W x v = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (hle x v hz) (norm_nonneg _)

theorem mul (ha : Boost W a) (hb : Boost W b) (hb₀ : ∀ x, 0 ≤ b x) :
    Boost W (fun x => a x * b x) := by
  intro S hs
  obtain ⟨T, ht, h⟩ := ha S hs
  obtain ⟨T', ht', h'⟩ := hb T ht
  refine ⟨T', ht', fun x v hv => ?_⟩
  obtain ⟨w, hw, he⟩ := h x v hv
  obtain ⟨w', hw', he'⟩ := h' x w hw
  refine ⟨w', hw', le_trans ?_ he'⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (hb₀ x)

theorem pow (ha : Boost W a) (ha₀ : ∀ x, 0 ≤ a x) (d : ℕ) :
    Boost W (fun x => a x ^ d) := by
  induction d with
  | zero => simpa using one W
  | succ d ih => simpa only [pow_succ] using ih.mul ha ha₀

theorem prod {ι : Type} {f : ι → X → ℝ}
    (h : ∀ i, Boost W (f i)) (h₀ : ∀ i x, 0 ≤ f i x) (s : Finset ι) :
    Boost W (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one W
  | insert i s hi ih =>
      simpa only [Finset.prod_insert hi, mul_comm (f i _)] using ih.mul (h i) (h₀ i)

theorem finprod {ι : Type} {f : ι → X → ℝ}
    (h : ∀ i, Boost W (f i)) (h₀ : ∀ i x, 0 ≤ f i x)
    (hfin : ∀ᶠ i in cofinite, ∀ x v, W x v ≠ 0 → f i x = 1) :
    Boost W (fun x => ∏ᶠ i, f i x) := by
  classical
  let s := Set.Finite.toFinset (show Set.Finite _ from hfin)
  refine (prod h h₀ s).mono (fun x v hv => ?_)
  apply le_of_eq
  apply finprod_eq_prod_of_mulSupport_subset
  intro i hi
  change f i x ≠ 1 at hi
  exact (Set.Finite.mem_toFinset _).mpr fun he => hi (he x v hv)

/-- Piecewise estimate (with 1 among the possible majorants). -/
theorem piece {ι : Type} [Finite ι] (f : ι → X → ℝ)
    (h : ∀ i, Boost W (f i)) (he : ∀ x, a x ≤ 1 ∨ ∃ i, a x ≤ f i x) :
    Boost W a := by
  intro S hs
  choose T ht hg using fun i => h i S hs
  refine ⟨S ∪ ⋃ i, T i, hs.union (isCompact_iUnion ht), fun x v hv => ?_⟩
  rcases he x with he | ⟨i, hi⟩
  · exact ⟨v, Or.inl hv, mul_le_of_le_one_right (norm_nonneg _) he⟩
  obtain ⟨w, hw, he⟩ := hg i x v hv
  exact ⟨w, Or.inr (Set.mem_iUnion.mpr ⟨i, hw⟩),
    (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans he⟩

theorem image {D : V → V} (hc : Continuous D)
    (he : ∀ x v, ‖W x v‖ * a x ≤ ‖W x (D v)‖) :
    Boost W a :=
  fun _ hs => ⟨_, hs.image hc, fun x v hv => ⟨_, Set.mem_image_of_mem D hv, he x v⟩⟩

end Boost

variable [SMul ℝ V] [ContinuousConstSMul ℝ V]

theorem Boost.const {W : X → V → ℂ} (h : ∀ x c v, W x ((c : ℝ) • v) = c • W x v)
    (c : ℝ) : Boost W (fun _ => c) := by
  refine image (continuous_const_smul c) fun x v => ?_
  rw [h, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)

private theorem growth (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ n * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
    rw [← sub_one_mul, norm_mul, hz, mul_one, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ih _

variable {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
variable (ψ : AddCharacter K)

/-- Along a line, if the slope converges, we can bound the increment
by subdividing. No description of the character needed. -/
theorem step (r y : K) (z w : ℂ)
    (h : Tendsto (fun t : ℝ => t⁻¹ • (((ψ (r * (t • y)) : ℂ) - 1) * z))
      (𝓝[≠] 0) (𝓝 w)) (b : ℝ) (hb : 0 < b) :
    ‖z‖ * (b * ‖(ψ ((b⁻¹ • r) * y) : ℂ) - 1‖) ≤ ‖w‖ := by
  have ht : Tendsto (fun n : ℕ => (b * n)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE _)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
  refine ge_of_tendsto (h.norm.comp ht) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have e : (b⁻¹ • r) * y = n • (r * ((b * n)⁻¹ • y)) := by
    rw [smul_mul_assoc, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
  rw [e, ψ.map_nsmul, Circle.coe_pow, Function.comp_apply, norm_smul, norm_mul,
    inv_inv, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (growth _ (Circle.norm_coe _) _) hb.le) (norm_nonneg _)).trans ?_
  exact (by ring : _ = _).le

/-- Absorption from slope limits for archimedean simple roots. -/
theorem Boost.of_slope [ProperSpace K] (hne : ψ ≠ 1)
    {W : X → V → ℂ} (hw : ∀ x c v, W x ((c : ℝ) • v) = c • W x v)
    {r : X → K} (hr : ∀ x, r x ≠ 0)
    (h : ∀ y : K, ∃ D : V → V, Continuous D ∧ ∀ x v,
      Tendsto (fun t : ℝ => t⁻¹ • (((ψ (r x * (t • y)) : ℂ) - 1) * W x v))
        (𝓝[≠] 0) (𝓝 (W x (D v)))) :
    Boost W (fun x => ‖r x‖) := by
  obtain ⟨u, hu⟩ : ∃ u, (ψ u : ℂ) ≠ 1 := by
    by_contra! he
    exact hne (AddCharacter.ext fun x => Subtype.ext (he x))
  obtain ⟨c, hc, hc'⟩ := exists_between (norm_pos_iff.mpr (sub_ne_zero.mpr hu))
  let U (y : K) := {z : K | c < ‖(ψ (z*y) : ℂ) - 1‖}
  have hU (y) : IsOpen (U y) := isOpen_lt continuous_const (by fun_prop)
  have hcvr : Metric.sphere 0 1 ⊆ ⋃ y, U y := by
    intro z hz
    have : z ≠ 0 := by rintro rfl; simp at hz
    refine Set.mem_iUnion.mpr ⟨z⁻¹ * u, ?_⟩
    simpa only [U, Set.mem_ofPred_eq, mul_inv_cancel_left₀ this] using hc'
  obtain ⟨s, hs⟩ := (isCompact_sphere ..).elim_finite_subcover U hU hcvr
  let z x := ‖r x‖⁻¹ • r x
  have hp x : 0 < ‖r x‖ := norm_pos_iff.mpr (hr x)
  refine piece (fun (y : s) x => ‖r x‖ * ‖(ψ (z x * y) : ℂ) - 1‖ * c⁻¹)
    (fun y => ?_) (fun x => Or.inr ?_)
  · obtain ⟨D, hd, he⟩ := h y
    refine mul (image hd ?_) (const hw _) (fun _ => inv_nonneg.mpr hc.le)
    exact fun x v => step ψ _ _ _ _ (he x v) _ (hp x)
  · have hz : z x ∈ Metric.sphere 0 1 := by
      simp [z, norm_smul, (hp x).ne']
    obtain ⟨y, hy, hy'⟩ := Set.mem_iUnion₂.mp (hs hz)
    refine ⟨⟨y, hy⟩, (le_mul_inv_iff₀ hc).mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (le_of_lt hy') (hp x).le

end OAI.NumberTheory.Langlands.MGL.TW
