module

public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.FilterLimit.Space
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Sobolev.ModesDefs
public import OAI.Yamabe.Sobolev.HartleyDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.Yamabe.TorusCap.Boundary.WeakODE
import OAI.Yamabe.Sobolev.SobolevEmbedding
import OAI.Yamabe.Sobolev.Product
import OAI.Yamabe.Sobolev.CompactEmbedding
import OAI.Yamabe.Manifolds.SpaceInterval
import OAI.Yamabe.Manifolds.Parametric.HigherDerivatives
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.TorusBasic

namespace OAI

/-!
# Smooth limit from rapid decay

For a family of solutions of a first-order evolution equation with
quadratic nonlinearity on the three-torus, deduce compactness in
all orders (in `FilterLimit` form) from uniform rapid decay of the spatial
Hartley coefficients.

At each high Sobolev level, compact containment follows from decay.
We obtain continuity and a strong ODE via pointwise evaluations.
All time derivatives then follow inductively, using
`SmoothOn_succ_of_interval` to obtain extendible smoothness at time zero.
-/

noncomputable section

namespace Yamabe.TorusCap.Boundary.Compactness

open Manifolds Sobolev Set Filter Topology
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8
set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {I : Type*}

local notation "T" => UnitAddTorus (Fin 3)

private theorem smoothOn_zero_interval {P F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : 0 ≤ a)
    {f : Param P × ℝ → F} (hf : ContinuousOn f (univ ×ˢ Icc 0 a)) :
    SmoothOn 0 f (univ ×ˢ Icc 0 a) := by
  let g (z : Param P × ℝ) := f (z.1, projIcc 0 a ha z.2)
  have hg : Continuous g :=
    hf.comp_continuous (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd))
      (fun z => ⟨mem_univ _, (projIcc 0 a ha z.2).property⟩)
  have hs : Smooth 0 g := by
    intro z
    rw [smoothAt_param_iff, parametric_zero_iff]
    exact Eventually.of_forall fun _ => hg.continuousAt
  exact hs.smoothOn.congr (fun z hz => by simp [g, projIcc_of_mem ha hz.2])

omit [FiniteDimensional ℝ E] in
private theorem bounded_levels {a : ℝ} {u : I → ℝ → T → E}
    (h : ∀ s : ℝ, ∃ C : ℝ, ∀ i, ∀ t ∈ Icc 0 a, ∀ k,
      frequencyWeight s k * ‖hartleyCoefficient (u i t) k‖ ≤ C) (s : ℝ) :
    ∃ D : ℝ, ∀ i, ∀ t ∈ Icc 0 a,
      WeightedSquareSummable s (hartleyCoefficient (u i t)) ∧ ‖modeOf s (u i t)‖ ≤ D := by
  obtain ⟨C, hC⟩ := h (s + 2)
  have hsum : Summable (fun k : Fin 3 → ℤ => C ^ 2 * frequencyWeight (-4) k) :=
    (summable_frequencyWeight (by norm_num)).mul_left _
  refine ⟨Real.sqrt (∑' k : Fin 3 → ℤ, C ^ 2 * frequencyWeight (-4) k), ?_⟩
  intro i t ht
  have hh k : (frequencyWeight s k * ‖hartleyCoefficient (u i t) k‖) ^ 2 ≤ C ^ 2 * frequencyWeight (-4) k := by
    rw [show s = (-2) + (s + 2) by ring, frequencyWeight_add, mul_assoc, mul_pow, mul_comm,
      sq (frequencyWeight (-2) k), ← frequencyWeight_add, show (-2 : ℝ) + -2 = -4 by norm_num]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (frequencyWeight_pos _ _).le (norm_nonneg _)) (hC i t ht k) 2)
      (frequencyWeight_pos _ _).le
  have hs := Summable.of_nonneg_of_le (fun k => sq_nonneg _) hh hsum
  refine ⟨hs, Real.le_sqrt_of_sq_le ?_⟩
  rw [Modes.norm_sq, coef_modeOf hs]
  exact hs.tsum_le_tsum hh hsum

/-- Conditions for an all-orders bootstrap on a closed interval. -/
structure Rapid (a σ : ℝ) (A : ((Fin 3 → ℝ) →L[ℝ] E) →L[ℝ] E) (Q : E →L[ℝ] E →L[ℝ] E)
    (u : I → ℝ → T → E) : Prop where
  nonneg : 0 ≤ a
  spatial : ∀ i, ∀ t ∈ Icc 0 a, Continuous (u i t)
  evolution : ∀ i, ∀ t ∈ Icc 0 a, ∀ y, HasDerivWithinAt
    (fun x => u i x y)
    (-σ • (A (Manifolds.diff (u i t) y) + Q (u i t y) (u i t y)))
    (Icc 0 a) t
  decay : ∀ s : ℝ, ∃ C : ℝ, ∀ i, ∀ t ∈ Icc 0 a, ∀ k, frequencyWeight s k * ‖hartleyCoefficient (u i t) k‖ ≤ C

namespace Rapid

variable {a σ : ℝ} {A : ((Fin 3 → ℝ) →L[ℝ] E) →L[ℝ] E} {Q : E →L[ℝ] E →L[ℝ] E}
    {u : I → ℝ → T → E} (h : Rapid a σ A Q u)

include h

omit [FiniteDimensional ℝ E] in
theorem mem (s : ℝ) (i : I) {t : ℝ} (ht : t ∈ Icc 0 a) : WeightedSquareSummable s
    (hartleyCoefficient (u i t)) :=
  (bounded_levels h.decay s).choose_spec i t ht |>.1

theorem compact (s : ℝ) :
    ∃ K : Set (Modes (Fin 3) E s), IsCompact K ∧
      ∀ i, ∀ t ∈ Icc 0 a, modeOf s (u i t) ∈ K := by
  obtain ⟨D, hd⟩ := bounded_levels h.decay (s + 1)
  let L : Modes (Fin 3) E (s + 1) →ₗ[ℝ] Modes (Fin 3) E s :=
    (Modes.lower (by linarith)).toLinearMap
  have hc : IsCompactOperator L := Modes.isCompactOperator_lower (by linarith)
  obtain ⟨K, hk, hsub⟩ := hc.image_closedBall_subset_compact D
  refine ⟨K, hk, ?_⟩
  intro i t ht
  refine hsub ⟨modeOf (s + 1) (u i t), mem_closedBall_zero_iff.mpr (hd i t ht).2, ?_⟩
  apply Modes.ext
  dsimp only [L, ContinuousLinearMap.coe_coe]
  rw [Modes.coef_lower, coef_modeOf (hd i t ht).1, coef_modeOf (h.mem _ i ht)]

variable (l : Ultrafilter I)

omit h in
/-- Pointwise ultralimit at level s. -/
def field (u : I → ℝ → T → E) (s : ℝ) : FilterLimit (l : Filter I) × ℝ → Modes (Fin 3) E s :=
  fun z => FilterLimit.extend (fun i => modeOf s (u i z.2))
    ((l : Filter I).limUnder fun i => modeOf s (u i z.2)) z.1

theorem horizontal (s : ℝ) (t : ℝ) (ht : t ∈ Icc 0 a) :
    Continuous (fun p => field l u s (p, t)) := by
  dsimp only [field]
  apply FilterLimit.continuous_extend.mpr
  let f := fun i => modeOf s (u i t)
  obtain ⟨K, hk, hm⟩ := h.compact s
  have hkm : K ∈ l.map f := show ∀ᶠ i in (l : Filter I), f i ∈ K from
    Eventually.of_forall fun i => hm i t ht
  obtain ⟨x, _, hx⟩ := hk.ultrafilter_le_nhds' _ hkm
  change Tendsto f l (𝓝 x) at hx
  rwa [hx.limUnder_eq]

omit h in
theorem dense_at : Dense (range (FilterLimit.at : I → FilterLimit (l : Filter I))) := by
  intro p
  cases p with
  | limitPoint =>
    exact isClosed_closure.mem_of_tendsto FilterLimit.tendsto_at
      (Eventually.of_forall (fun _ => subset_closure (mem_range_self _)))
  | «at» i => exact subset_closure (mem_range_self _)

theorem compact_field (s : ℝ) :
    ∃ K : Set (Modes (Fin 3) E s), IsCompact K ∧
      ∀ p, ∀ t ∈ Icc 0 a, field l u s (p, t) ∈ K := by
  obtain ⟨K, hk, hm⟩ := h.compact s
  refine ⟨K, hk, ?_⟩
  intro p t ht
  refine closure_minimal ?_ (hk.isClosed.preimage (h.horizontal l s t ht)) (dense_at l p)
  rintro _ ⟨i, rfl⟩
  exact hm i t ht

local notation "low" => (Fintype.card (Fin 3) : ℝ) / 2

variable {s : ℝ}

theorem eval_field_at (hs : low < s) (i : I) {t : ℝ} (ht : t ∈ Icc 0 a) :
    (field l u s (.at i, t)).eval = u i t :=
  eval_modeOf hs (h.spatial i t ht) (h.mem _ i ht)

omit h in
theorem sep (hs : low < s) (x y : Modes (Fin 3) E s)
    (hxy : ∀ z, Modes.evalAt hs z x = Modes.evalAt hs z y) : x = y :=
  Modes.eval_injective hs <| funext fun z => by simpa using hxy z

section
omit h
variable (σ A Q)

/-- Sobolev-level evolution vector field. -/
def rhs (hs : low < s) (x : Modes (Fin 3) E (s + 1)) : Modes (Fin 3) E s :=
  let y := Modes.lower (show s ≤ s + 1 by linarith) x
  have hs' : 0 ≤ s := le_trans (by positivity) hs.le
  (-σ) • (Modes.map A (Modes.spatial le_rfl x) + Modes.bilin Q hs hs' le_rfl y y)

theorem smooth_rhs (hs : low < s) (n : ℕ∞) : Smooth n (rhs σ A Q hs) := by
  apply Smooth.of_contDiff
  unfold rhs
  fun_prop

theorem rhs_eval (hs : low < s) (x : Modes (Fin 3) E (s + 1)) (y : T) :
    (rhs σ A Q hs x).eval y =
      -σ • (A (Manifolds.diff x.eval y) + Q (x.eval y) (x.eval y)) := by
  have hdiff : (Modes.spatial (show s + 1 ≤ s + 1 from le_rfl) x).eval y =
      Manifolds.diff x.eval y := by
    obtain ⟨z, rfl⟩ := torusQuotient_surjective y
    rw [diff_at_torusQuotient]
    exact (x.hasFDerivAt_eval le_rfl hs z).fderiv.symm
  dsimp only [rhs]
  rw [Modes.eval_smul hs, Pi.smul_apply, Modes.eval_add hs, Pi.add_apply, Modes.eval_map hs]
  dsimp only
  rw [hdiff, Modes.eval_bilin _ _ _ _ _ _ hs, Modes.eval_lower]

end

theorem weak (hs : low < s) (y : T) :
    ∀ p ∈ range FilterLimit.at, ∀ t ∈ Icc 0 a, HasDerivWithinAt
      (fun x => Modes.evalAt hs y (field l u s (p, x)))
      (Modes.evalAt hs y ((rhs σ A Q hs ∘ field l u (s + 1)) (p, t))) (Icc 0 a) t := by
  rintro _ ⟨i, rfl⟩ t ht
  simp only [Function.comp_apply, Modes.evalAt_apply, rhs_eval]
  rw [h.eval_field_at l (by linarith : low < s + 1) i ht]
  have he x (hx : x ∈ Icc 0 a) := congrFun (h.eval_field_at l hs i hx) y
  exact (h.evolution i t ht y).congr he (he t ht)

theorem continuous_field (hs : low < s) :
    ContinuousOn (field l u s) (univ ×ˢ Icc 0 a) := by
  refine joint_of_weak (dense_at l) (Modes.evalAt hs) (sep hs)
    _ (rhs σ A Q hs ∘ field l u (s + 1))
    (h.horizontal l s) (h.compact_field l s) ?_ (h.weak l hs)
  obtain ⟨K, hK, hm⟩ := h.compact_field l (s + 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (smooth_rhs σ A Q hs 0).continuous.continuousOn
  exact ⟨C, fun p _ t ht => hC _ (hm p t ht)⟩

theorem smooth_field (hs : low < s) (n : ℕ) :
    SmoothOn n (field l u s) (univ ×ˢ Icc 0 a) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero]
    exact smoothOn_zero_interval h.nonneg (h.continuous_field l hs)
  | succ n ih =>
    have hc := h.continuous_field l hs
    have hs' : low < s + 1 := by linarith
    have hd := (smooth_rhs σ A Q hs n).comp_smoothOn (ih hs')
    rw [Nat.cast_succ]
    exact SmoothOn_succ_of_interval hc
      (derivative_of_weak (dense_at l) (Modes.evalAt hs) (sep hs)
        _ _ hc hd.continuousOn (h.weak l hs)) hd

omit h in
def limit (u : I → ℝ → T → E) : ℝ × T → E :=
  fun z => (field l u 2 (.limitPoint, z.1)).eval z.2

theorem eval_eq (hs : low < s) (p : FilterLimit (l : Filter I))
    (t : ℝ) (ht : t ∈ Icc 0 a) (y : T) :
    FilterLimit.extend₂ (fun i => Function.uncurry (u i)) (limit l u) (p, t, y) =
      Modes.evalAt hs y (field l u s (p, t)) := by
  cases p with
  | «at» i =>
    rw [FilterLimit.extend₂_at, Modes.evalAt_apply, h.eval_field_at l hs i ht]
    rfl
  | limitPoint =>
    have ht' : low < 2 := by norm_num
    have hall (p : FilterLimit (l : Filter I)) : Modes.evalAt ht' y (field l u 2 (p, t)) =
        Modes.evalAt hs y (field l u s (p, t)) := by
      refine closure_minimal ?_ (isClosed_eq
        ((Modes.evalAt ht' y).continuous.comp (h.horizontal l _ t ht))
        ((Modes.evalAt hs y).continuous.comp (h.horizontal l _ t ht))) (dense_at l p)
      rintro _ ⟨i, rfl⟩
      simp only [mem_ofPred_eq, Function.comp_apply, Modes.evalAt_apply,
        h.eval_field_at l hs i ht, h.eval_field_at l ht' i ht]
    rw [FilterLimit.extend₂_limitPoint]
    exact (Modes.evalAt_apply ht' y _).symm.trans (hall .limitPoint)

theorem smooth : SmoothOn ⊤
    (FilterLimit.extend₂ (l := (l : Filter I))
      (fun i => Function.uncurry (u i)) (limit l u))
    (univ ×ˢ (Icc 0 a ×ˢ univ)) := by
  rw [smoothOn_top]
  intro n
  obtain ⟨s, hsn⟩ := exists_gt (low + (n : ℝ))
  have hs : low < s := (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans_lt hsn
  have heval : Smooth n (Modes.evalAt (E := E) hs) := by
    rw [smooth_via_torus_iff, smooth_iff]
    simpa using! Modes.contDiff_evalAt (E := E) hs hsn
  refine ((heval.comp_smoothOn smoothOn_snd.snd).clm_apply
    ((h.smooth_field l hs n).comp (smoothOn_fst.prodMk smoothOn_snd.fst)
      (fun x hx => ⟨hx.1, hx.2.1⟩))).congr ?_
  exact fun x hx => h.eval_eq l hs x.1 _ hx.2.1 _

end Rapid

/-- If all coefficient decay bounds hold uniformly on shorter intervals,
an ultralimit is smooth up to time zero. -/
public theorem rapid_smooth (l : Ultrafilter I) (b σ : ℝ)
    (A : ((Fin 3 → ℝ) →L[ℝ] E) →L[ℝ] E)
    (Q : E →L[ℝ] E →L[ℝ] E) (u : I → ℝ → T → E)
    (hc : ∀ i, ∀ t ∈ Ico 0 b, Continuous (u i t))
    (hev : ∀ i, ∀ t ∈ Ico 0 b, ∀ y, HasDerivWithinAt
      (fun x => u i x y)
      (-σ • (A (Manifolds.diff (u i t) y) + Q (u i t y) (u i t y)))
      (Ico 0 b) t)
    (hd : ∀ s : ℝ, ∀ a < b, ∃ C : ℝ, ∀ i, ∀ t ∈ Icc 0 a, ∀ k,
      frequencyWeight s k * ‖hartleyCoefficient (u i t) k‖ ≤ C) :
    ∃ v, SmoothOn ⊤ (FilterLimit.extend₂ (l := (l : Filter I))
      (fun i => Function.uncurry (u i)) v) (univ ×ˢ (Ico 0 b ×ˢ univ)) := by
  refine ⟨Rapid.limit l u, ?_⟩
  rintro ⟨p, t, y⟩ ⟨hp, ⟨ht, htb⟩, hy⟩
  obtain ⟨a, hta, hab⟩ := exists_between htb
  have sub : Icc 0 a ⊆ Ico 0 b := fun x hx => ⟨hx.1, hx.2.trans_lt hab⟩
  have h : Rapid a σ A Q u :=
    ⟨ht.trans hta.le, fun i x hx => hc i x (sub hx),
      fun i x hx y => (hev i x (sub hx) y).mono sub, fun s => hd s a hab⟩
  refine (h.smooth l (p, t, y) ⟨hp, ⟨ht, hta.le⟩, hy⟩).mono_of_mem_nhdsWithin ?_
  have hn : {z : FilterLimit (l : Filter I) × ℝ × T | z.2.1 ≤ a} ∈ 𝓝 (p, t, y) :=
    continuous_snd.fst.continuousAt (Iic_mem_nhds hta)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with z hz hz'
  exact ⟨hz.1, ⟨hz.2.1.1, hz'⟩, hz.2.2⟩

end Yamabe.TorusCap.Boundary.Compactness

end

end OAI
