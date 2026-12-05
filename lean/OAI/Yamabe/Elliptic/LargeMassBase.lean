module
public import OAI.Yamabe.NormedInstances.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace OAI

/-!
# Functional analytic tools for the massive parametrix

At high Sobolev levels X = H^(m+2) and Y = H^m, consider a second-order operator
L : X → Y and the inclusion j : X → Y. The Uniform hypothesis says that L + t j
has uniformly bounded right inverses for t → ∞; Approx asks only for approximate
right inverses on the range of a given target map.

Uniform will hold for a frozen-coefficient elliptic operator on the torus by its
Fourier expansion. Then Uniform.stable handles variable coefficients. Uniform.solver
gives smallness even in the intermediate norm H^(m+1), by compactness. This makes
cutoff errors [L,χ] (of order only 1) small when patching to produce the global
approximate right inverse.
-/

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

@[expose] public section
namespace Yamabe.Elliptic.LargeMass

open Filter Topology

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The family `t • j + L` has uniformly bounded right inverses for large `t`. -/
def Uniform (j L : X →L[ℝ] Y) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∃ G : Y →L[ℝ] X, ‖G‖ ≤ C ∧ (t • j + L).comp G = 1

/-- The uniform right inverse property is open in `L`. -/
theorem Uniform.stable [CompleteSpace Y] {j L : X →L[ℝ] Y}
    (h : Uniform j L) : ∀ᶠ L' in 𝓝 L, Uniform j L' := by
  obtain ⟨C, hC, h⟩ := h
  have hnear : ∀ᶠ a : Y →L[ℝ] Y in 𝓝 1, IsUnit a ∧ ‖Ring.inverse a‖ < 2 := by
    have hc : ContinuousAt Ring.inverse (1 : Y →L[ℝ] Y) :=
      NormedRing.inverse_continuousAt (R := Y →L[ℝ] Y) (1 : (Y →L[ℝ] Y)ˣ)
    refine Eventually.and (Units.isOpen.mem_nhds isUnit_one)
      (hc.norm.eventually (gt_mem_nhds ?_))
    simp only [Ring.inverse_one]
    exact lt_of_le_of_lt ContinuousLinearMap.norm_id_le one_lt_two
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp hnear
  have hc : ContinuousAt (fun L' => ‖L' - L‖ * C) L :=
    (continuousAt_id.sub continuousAt_const).norm.mul continuousAt_const
  filter_upwards [hc.eventually (gt_mem_nhds (show ‖L - L‖ * C < δ by simpa using hδ))]
    with L' hL'
  refine ⟨C * 2, mul_nonneg hC zero_le_two, ?_⟩
  filter_upwards [h] with t ht
  obtain ⟨G, hG, hG'⟩ := ht
  let a := (t • j + L').comp G
  have ha : dist a 1 < δ := by
    rw [dist_eq_norm, ← hG']
    unfold a
    rw [← ContinuousLinearMap.sub_comp, add_sub_add_left_eq_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
      ((mul_le_mul_of_nonneg_left hG (norm_nonneg _)).trans_lt hL')
  obtain ⟨hu, hb⟩ := hnear ha
  refine ⟨G.comp (Ring.inverse a), ?_, ?_⟩
  · exact (G.opNorm_comp_le _).trans (mul_le_mul hG hb.le (norm_nonneg _) hC)
  · exact Ring.mul_inverse_cancel a hu

/-- A family of right inverses, but solving only locally. The relation `A` is to express
equality on an open set. The smallness in the intermediate norm means we can easily
cut off to that set and produce a global approximate right inverse. -/
def SolvesOn (j L : X →L[ℝ] Y) (i : X →L[ℝ] Z) (A : Y → Y → Prop) : Prop :=
  ∃ G : ℝ → Y →L[ℝ] X, Tendsto (fun t ↦ i.comp (G t)) atTop (𝓝 0) ∧
    ∀ᶠ t : ℝ in atTop, ∀ y, A ((t • j + L) (G t y)) y

/-- Uniformity forces norm convergence to zero at any intermediate compact level. -/
theorem Uniform.solver {j L : X →L[ℝ] Y} (h : Uniform j L)
    (i : X →L[ℝ] Z) (b : Z →L[ℝ] Y) (hb : Function.Injective b)
    (hi : IsCompactOperator i) (hj : j = b.comp i) :
    SolvesOn j L i Eq := by
  subst j
  obtain ⟨C, _, h⟩ := h
  obtain ⟨G, hG⟩ := h.choice
  obtain ⟨K, hK, hiK⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := i.toLinearMap) hi C
  refine ⟨G, Metric.tendsto_nhds.mpr ?_, hG.mono fun t ht y ↦ DFunLike.congr_fun ht.2 y⟩
  intro ε hε
  let U := Metric.ball (0:Z) (ε / 2)
  have hzero : 0 ∉ b '' (K \ U) := by
    rintro ⟨z, hz, he⟩
    have : z = 0 := hb (he.trans (map_zero _).symm)
    subst z
    exact hz.2 (Metric.mem_ball_self (half_pos hε))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.isOpen_iff.mp
    ((hK.diff Metric.isOpen_ball).image b.continuous).isClosed.isOpen_compl _ hzero
  filter_upwards [hG, eventually_gt_atTop ((1 + ‖L‖ * C) / δ), eventually_gt_atTop 0]
    with t ht htδ htpos
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
  intro y hy
  have hd : ‖G t y‖ ≤ C := calc
    ‖G t y‖ ≤ ‖G t‖ * ‖y‖ := (G t).le_opNorm _
    _ ≤ C := by rw [hy, mul_one]; exact ht.1
  have he : t • b (i (G t y)) = y - L (G t y) := by
    rw [eq_sub_iff_add_eq]
    exact DFunLike.congr_fun ht.2 y
  have hnorm : ‖b (i (G t y))‖ < δ := by
    rw [← mul_lt_mul_iff_right₀ htpos]
    calc
      t * ‖b (i (G t y))‖ = ‖t • b (i (G t y))‖ := by
        rw [norm_smul, Real.norm_of_nonneg htpos.le]
      _ = ‖y - L (G t y)‖ := by rw [he]
      _ ≤ 1 + ‖L‖ * C := (norm_sub_le _ _).trans (add_le_add hy.le
             ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))))
      _ < t * δ := (div_lt_iff₀ hδ).mp htδ
  have hmem : i (G t y) ∈ U := by
    by_contra hnot
    apply hsmall (mem_ball_zero_iff.mpr hnorm)
    exact ⟨_, ⟨hiK ⟨_, mem_closedBall_zero_iff.mpr hd, rfl⟩, hnot⟩, rfl⟩
  exact (mem_ball_zero_iff.mp hmem).le

/-- An asymptotic right-lift of a given operator, as the mass goes to infinity. -/
def Approx (j L : X →L[ℝ] Y) (a : Z →L[ℝ] Y) : Prop :=
  ∃ G : ℝ → Z →L[ℝ] X, Tendsto (fun t ↦ (t • j + L).comp (G t)) atTop (𝓝 a)

theorem Approx.zero (j L : X →L[ℝ] Y) : Approx j L (0 : Z →L[ℝ] Y) := by
  refine ⟨fun _ ↦ 0, ?_⟩
  simpa only [ContinuousLinearMap.comp_zero] using
    (tendsto_const_nhds (x := (0 : Z →L[ℝ] Y)))

theorem Approx.add {j L : X →L[ℝ] Y} {a a' : Z →L[ℝ] Y}
    (h : Approx j L a) (h' : Approx j L a') : Approx j L (a + a') := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hG'⟩ := h'
  refine ⟨fun t ↦ G t + G' t, ?_⟩
  simp only [ContinuousLinearMap.comp_add]
  exact hG.add hG'

theorem Approx.sum {ι : Type*} (s : Finset ι) (f : ι → Z →L[ℝ] Y)
    {j L : X →L[ℝ] Y} (h : ∀ i, Approx j L (f i)) : Approx j L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero ..
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Approx.surjective [CompleteSpace Y] {j L : X →L[ℝ] Y}
    (h : Approx j L (1 : Y →L[ℝ] Y)) :
    ∀ᶠ t : ℝ in atTop, Function.Surjective ⇑(t • j + L) := by
  obtain ⟨G, hG⟩ := h
  filter_upwards [hG (Units.isOpen.mem_nhds isUnit_one)] with t ht y
  let a := (t • j + L).comp (G t)
  exact ⟨G t (Ring.inverse a y), DFunLike.congr_fun (Ring.mul_inverse_cancel a ht) y⟩

/-- Positive rescaling of `L` preserves uniformity. -/
theorem Uniform.rescale {j L : X →L[ℝ] Y} (h : Uniform j L) {c : ℝ} (hc : 0 < c) :
    Uniform j (c • L) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨‖c⁻¹‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  have ht : Tendsto (fun t ↦ c⁻¹ * t) atTop atTop :=
    Tendsto.const_mul_atTop (inv_pos.mpr hc) tendsto_id
  filter_upwards [ht.eventually h] with t ht'
  obtain ⟨G, hG, hG'⟩ := ht'
  refine ⟨c⁻¹ • G, ?_, ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hG (norm_nonneg _)
  · rw [ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.smul_comp,
        smul_add, smul_smul, inv_smul_smul₀ hc.ne']
    exact hG'

open ContinuousLinearMap

variable {j L : X →L[ℝ] Y} {i : X →L[ℝ] Z} {A : Y → Y → Prop}

/-- Transplant an exact solver across a local chart type correspondence. -/
theorem SolvesOn.transfer {X' Y' Z' : Type*}
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    {j' L' : X' →L[ℝ] Y'} {i' : X' →L[ℝ] Z'}
    (h : SolvesOn j' L' i' Eq)
    (pull : Y →L[ℝ] Y') (push : X' →L[ℝ] X) (pushMid : Z' →L[ℝ] Z)
    (hi : ∀ x, i (push x) = pushMid (i' x))
    (ha : ∀ (t : ℝ) y x, (t • j' + L') x = pull y → A ((t • j + L) (push x)) y) :
    SolvesOn j L i A := by
  obtain ⟨G, hG, hG'⟩ := h
  refine ⟨fun t ↦ push.comp ((G t).comp pull), ?_, ?_⟩
  · let T := ((compL ℝ Y Y' Z).flip pull).comp (compL ℝ Y' Z' Z pushMid)
    have ht : Tendsto T (𝓝 0) (𝓝 0) := map_zero T ▸ T.continuous.continuousAt
    refine (ht.comp hG).congr' (Eventually.of_forall fun t ↦ ?_)
    exact DFunLike.ext _ _ fun y ↦ (hi _).symm
  · exact hG'.mono fun t ht y ↦ ha t y _ (ht _)

/-- Cut off a local solver to obtain an asymptotic lift. The crucial hypothesis is
that the commutator with the cutoff drops order (`Z`, not `X`). -/
theorem SolvesOn.cutoff (h : SolvesOn j L i A) (c : Y →L[ℝ] Y) (c' : X →L[ℝ] X)
    (hc : ∀ a b, A a b → c a = c b)
    (hj : ∀ x, j (c' x) = c (j x))
    (B : Z →L[ℝ] Y) (hB : ∀ x, L (c' x) = c (L x) + B (i x)) :
    Approx j L c := by
  obtain ⟨G, hG, hG'⟩ := h
  refine ⟨fun t ↦ c'.comp (G t), ?_⟩
  have ht : Tendsto (compL ℝ Y Z Y B) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (compL ℝ Y Z Y B).continuous.tendsto 0
  rw [← add_zero c]
  refine ((tendsto_const_nhds (x := c)).add (ht.comp hG)).congr' ?_
  filter_upwards [hG'] with t ht
  refine DFunLike.ext _ _ fun y ↦ ?_
  change c y + B (i (G t y)) = t • j (c' (G t y)) + L (c' (G t y))
  rw [hB, hj, ← add_assoc, ← map_smul, ← map_add]
  exact congrArg (· + _) (hc _ _ (ht y)).symm

end Yamabe.Elliptic.LargeMass

end

/-!
# The multiplier bound for a parameter-elliptic symbol
-/

public section
namespace Yamabe.Elliptic.LargeMass

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

private theorem cone_inverse (p : E → V →L[ℝ] V) (hp : Continuous p)
    (hs : ∀ (r : ℝ) x, p (r • x) = (r ^ 2) • p x)
    (hn : ∀ x ≠ 0, ∀ v, p x v = 0 → v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≠ 0, ∃ B : V →L[ℝ] V,
      ‖x‖ ^ 2 * ‖B‖ ≤ C ∧ ∀ v, p x (B v) = v := by
  have hu (x : E) (hx : x ∈ Metric.sphere (0:E) 1) : IsUnit (p x) := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot,
        LinearMap.ker_eq_bot']
    exact hn x (by rintro rfl; simp at hx)
  have hc : ContinuousOn (fun x ↦ Ring.inverse (p x)) (Metric.sphere (0:E) 1) := by
    intro x hx
    have : ContinuousAt Ring.inverse (p x) := NormedRing.inverse_continuousAt (hu x hx).unit
    exact (this.comp hp.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right .., ?_⟩
  intro x hx
  let r := ‖x‖⁻¹
  let y := r • x
  have hr : 0 ≤ r := inv_nonneg.mpr (norm_nonneg _)
  have hy : y ∈ Metric.sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    rw [show y = r • x from rfl, norm_smul, Real.norm_of_nonneg hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  refine ⟨r ^ 2 • Ring.inverse (p y), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r),
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_pow, one_mul]
    exact (hC y hy).trans (le_max_left ..)
  · intro v
    rw [smul_apply, map_smul, ← smul_apply, ← hs]
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu y hy)) v

/-- Uniform multiplier estimate for the large mass resolvent. The sign is set up for
a second-order operator with real principal symbol `q` (without Fourier factor i²).
-/
theorem symbol_inverse (q : E → V →L[ℝ] V) (hq : Continuous q)
    (hs : ∀ (r : ℝ) ξ, q (r • ξ) = (r ^ 2) • q ξ)
    (hn : ∀ (t : ℝ) ξ, 0 ≤ t → (0 < t ∨ ξ ≠ 0) →
      ∀ v, t • v = q ξ v → v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 1 ≤ t → ∀ ξ, ∃ B : V →L[ℝ] V,
      ‖B‖ ≤ C / (1 + ‖ξ‖) ^ 2 ∧ ∀ v, t • B v - q ξ (B v) = v := by
  let p (x : ℝ × E) := x.1 ^ 2 • (1 : V →L[ℝ] V) - q x.2
  have hp : Continuous p :=
    ((continuous_fst.pow 2).smul continuous_const).sub (hq.comp continuous_snd)
  have hps (r : ℝ) (x : ℝ × E) : p (r • x) = (r ^ 2) • p x := by
    simp only [p, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, hs, smul_sub, smul_smul]
  have hpn : ∀ x ≠ 0, ∀ v, p x v = 0 → v = 0 := by
    rintro ⟨t, ξ⟩ h v hv
    have h' : 0 < t ^ 2 ∨ ξ ≠ 0 := by
      by_cases ht : t = 0
      · right
        rintro rfl
        subst t
        exact h rfl
      left
      exact sq_pos_of_ne_zero ht
    exact hn _ _ (sq_nonneg t) h' v (sub_eq_zero.mp hv)
  obtain ⟨C, hC, hb⟩ := cone_inverse p hp hps hpn
  refine ⟨2 ^ 2 * C, mul_nonneg (sq_nonneg _) hC, ?_⟩
  intro t ht ξ
  let x := (√t, ξ)
  have hx : 1 ≤ ‖x‖ := by
    rw [Prod.norm_mk, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.one_le_sqrt.mpr ht).trans (le_max_left ..)
  obtain ⟨B, hB, hB'⟩ := hb x (norm_pos_iff.mp (zero_lt_one.trans_le hx))
  refine ⟨B, ?_, ?_⟩
  · rw [le_div_iff₀ (pow_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)) _),
        mul_comm ‖B‖]
    have hr : 1 + ‖ξ‖ ≤ 2 * ‖x‖ := by
      rw [two_mul]
      exact add_le_add hx (le_max_right ..)
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg ξ)) hr 2) (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  · simpa only [p, x, Real.sq_sqrt (zero_le_one.trans ht)] using! hB'

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
open Filter Topology ContinuousLinearMap

/-- The condition "injective at every nonzero covector" is open. -/
theorem injective_open (σ : E →L[ℝ] V →L[ℝ] W)
    (h : ∀ ξ : E, ξ ≠ 0 → Function.Injective (σ ξ)) :
    ∀ᶠ τ in 𝓝 σ, ∀ ξ : E, ξ ≠ 0 → Function.Injective (τ ξ) := by
  have hu : ∀ᶠ τ in 𝓝 σ, ∀ ξ ∈ Metric.sphere (0:E) 1, Function.Injective (τ ξ) := by
    apply (isCompact_sphere (0:E) 1).eventually_forall_of_forall_eventually
    intro ξ hξ
    have hc : ContinuousAt (fun p => p.1 p.2) (σ, ξ) :=
      (continuous_fst.clm_apply continuous_snd).continuousAt
    exact hc (isOpen_injective.mem_nhds (h ξ (by rintro rfl; simp at hξ)))
  filter_upwards [hu] with τ hτ ξ hξ x y he
  apply hτ (‖ξ‖⁻¹ • ξ)
  · rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)
  · rw [map_smul, smul_apply, smul_apply, he]

private noncomputable def postTwo
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : V →L[ℝ] E →L[ℝ] U) : (U →L[ℝ] W) →L[ℝ] V →L[ℝ] E →L[ℝ] W :=
  let T := (compL ℝ V (E →L[ℝ] U) (E →L[ℝ] W)).flip
  (T L).comp (compL ℝ E U W)

/-- Principal symbol map, from coefficient to its symbol. -/
noncomputable def principal :
    ((E →L[ℝ] V) →L[ℝ] W) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] W :=
  postTwo (smulRightL ℝ E V)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem principal_apply (A : (E →L[ℝ] V) →L[ℝ] W) (ξ : E →L[ℝ] ℝ) (v : V) :
    principal A ξ v = A (ξ.smulRight v) := by unfold principal; exact rfl

theorem comp_inverse (σ : E →L[ℝ] V →L[ℝ] W) (σ' : E →L[ℝ] W →L[ℝ] V)
    (h : ∀ (t : ℝ) ξ, 0 ≤ t → (0 < t ∨ ξ ≠ 0) →
      ∀ v, t • v = σ' ξ (σ ξ v) → v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 1 ≤ t → ∀ ξ, ∃ B : V →L[ℝ] V,
      ‖B‖ ≤ C / (1 + ‖ξ‖) ^ 2 ∧ ∀ v, t • B v - σ' ξ (σ ξ (B v)) = v := by
  refine symbol_inverse (fun ξ => (σ' ξ).comp (σ ξ))
    (σ'.continuous.clm_comp σ.continuous) ?_ h
  intro r ξ
  rw [map_smul, map_smul, comp_smul, smul_comp, smul_smul, sq]

end Yamabe.Elliptic.LargeMass

end

end OAI
