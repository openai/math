module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.UnitActions
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation

/-!
# Centered exponential walks

A step is the center of a circular family of exponential motions. The
diffusive scaling holds the product of step count and squared step size
fixed in the limit. The limit laws record convergence, the semigroup law,
and the product formula used for matrix actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Schanuel.CAT
open Filter Topology

lemma wCenter_rotate {X : Type*} [MetricSpace X] [WSpace X] [DiskSpace X]
    (u v : C(Circle, X)) (a : Circle) (h : ∀ z, u z = v (a * z)) :
    wCenter u = wCenter v := by
  obtain ⟨f, hf, hf'⟩ := DiskSpace.extend v
  have hu : wCenter u = f ((a : ℂ) * 0) := by
    apply hf.center (fun z => (a : ℂ) * z) ⟨by fun_prop, by fun_prop⟩
    · intro z; simp [Metric.mem_closedBall]
    · exact fun z => (h z).trans (hf' _).symm
  have hv : wCenter v = f 0 :=
    hf.center id ⟨continuousOn_id, differentiableOn_id⟩ (Set.mapsTo_id _)
      v (fun z => (hf' _).symm)
  rw [hu, hv, mul_zero]


section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Direction at phase ζ. -/
def circleDirection (v : V × V) (ζ : Circle) : V :=
  (ζ : ℂ).re • v.1 + (ζ : ℂ).im • v.2

@[fun_prop] lemma continuous_circleDirection {Y : Type*} [TopologicalSpace Y]
    {v : Y → V × V} {ζ : Y → Circle} (hv : Continuous v) (hζ : Continuous ζ) :
    Continuous (fun y => circleDirection (v y) (ζ y)) := by unfold circleDirection; fun_prop

@[simp] lemma circleDirection_neg (v : V × V) (ζ : Circle) : circleDirection v (-ζ) = -circleDirection v ζ := by
  simp [circleDirection]; abel

@[simp] lemma circleDirection_zero (ζ : Circle) : circleDirection (0 : V × V) ζ = 0 := by simp [circleDirection]

lemma circleDirection_smul (s : ℝ) (v : V × V) (ζ : Circle) :
    circleDirection (s • v) ζ = s • circleDirection v ζ := by
  simp only [circleDirection, Prod.smul_fst, Prod.smul_snd, smul_add]
  rw [smul_comm s, smul_comm s]

end

def diffusionScaling (t : ℝ) : Filter (ℝ × ℕ) :=
  comap (fun p : ℝ × ℕ => (p.1, (p.2:ℝ) * p.1^2)) (𝓝 (0, t))

lemma tendsto_diffusionScaling {Y : Type*} {l : Filter Y} {δ : Y → ℝ} {n : Y → ℕ} {t : ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (ht : Tendsto (fun y => n y * δ y ^ 2) l (𝓝 t)) :
    Tendsto (fun y => (δ y, n y)) l (diffusionScaling t) :=
  tendsto_comap_iff.mpr (hδ.prodMk_nhds ht)

lemma tendsto_sqrt_diffusionScaling {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (√(t/n), n)) atTop (diffusionScaling t) := by
  apply tendsto_diffusionScaling
  · simpa using (tendsto_const_div_atTop_nhds_zero_nat t).sqrt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Real.sq_sqrt (show 0 ≤ t / n by positivity)]
    field_simp

lemma diffusionScaling_neBot {t : ℝ} (ht : 0 ≤ t) : (diffusionScaling t).NeBot :=
  (tendsto_sqrt_diffusionScaling ht).neBot

namespace IsometricUnitAction

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
variable {X : Type*} [MetricSpace X] (ρ : IsometricUnitAction A X)

def exponentialLoop (v : A × A) (δ : ℝ) (x : X) : C(Circle, X) :=
  ⟨fun ζ => ρ.actExp (δ • circleDirection v ζ) x, by fun_prop⟩

@[simp] lemma exponentialLoop_apply (v) (δ) (x) (ζ) :
    ρ.exponentialLoop v δ x ζ = ρ.actExp (δ • circleDirection v ζ) x := rfl

variable [WSpace X]

/-- W commutes with the action, and is invariant by loop rotation. -/
structure Compatible : Prop where
  wMap : ∀ g, WMap (ρ.act g)
  rotate (u v : C(Circle, X)) (a : Circle) (h : ∀ z, u z = v (a * z)) :
    wCenter u = wCenter v

/-- One step of size δ, corresponding to elapsed time δ². -/
def centeredStep (v : A × A) (δ : ℝ) (x : X) : X :=
  wCenter (ρ.exponentialLoop v δ x)

lemma centeredStep_eq (v) (δ) (x) (f : C(Circle, X)) (hf : ∀ ζ, f ζ = ρ.actExp (δ • circleDirection v ζ) x) :
    ρ.centeredStep v δ x = wCenter f :=
  congrArg _ (ContinuousMap.ext fun ζ => (hf ζ).symm)

@[fun_prop] lemma continuous_tick {Y : Type*} [TopologicalSpace Y]
    {v : Y → A × A} {δ : Y → ℝ} {x : Y → X}
    (hv : Continuous v) (hd : Continuous δ) (hx : Continuous x) :
    Continuous (fun y => ρ.centeredStep (v y) (δ y) (x y)) := by
  apply continuous_wCenter.comp
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Y × Circle => ρ.actExp (δ p.1 • circleDirection (v p.1) p.2) (x p.1))
  fun_prop

lemma lipschitz_centeredStep (v) (δ) : LipschitzWith 1 (ρ.centeredStep v δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [centeredStep] using dist_wCenter_le (ρ.exponentialLoop v δ x) (ρ.exponentialLoop v δ y)

lemma centeredStep_zero (v) (x) : ρ.centeredStep v 0 x = x := by
  rw [ρ.centeredStep_eq v 0 x (ContinuousMap.const _ x) (by simp), wCenter_const]

lemma zero_centeredStep (δ) (x) : ρ.centeredStep 0 δ x = x := by
  rw [ρ.centeredStep_eq 0 δ x (ContinuousMap.const _ x) (by simp), wCenter_const]

lemma centeredStep_neg (h : ρ.Compatible) (v) (δ) : ρ.centeredStep v (-δ) = ρ.centeredStep v δ := by
  funext x
  unfold centeredStep
  apply h.rotate _ _ (-1)
  simp

lemma centeredStep_smul (r : ℝ) (v) (δ) : ρ.centeredStep (r • v) δ = ρ.centeredStep v (r * δ) := by
  funext x
  refine ρ.centeredStep_eq _ _ _ (ρ.exponentialLoop v _ x) ?_
  intro ζ
  rw [exponentialLoop_apply, circleDirection_smul, smul_smul, mul_comm δ]

/-- Limit semigroup; identity also at negative time. -/
def diffusion (v : A × A) (t : ℝ) (x : X) : X :=
  letI : Nonempty X := ⟨x⟩
  limUnder (diffusionScaling (max t 0)) (fun p => (ρ.centeredStep v p.1)^[p.2] x)

lemma diffusion_max (v) (t) : ρ.diffusion v (max t 0) = ρ.diffusion v t := by
  unfold diffusion; simp

/-- CLT assertions. -/
structure LimitLaws : Prop where
  tendsto_iterate_centeredStep (v) {t : ℝ} (ht : 0 ≤ t) (x) :
    Tendsto (fun p : ℝ × ℕ => (ρ.centeredStep v p.1)^[p.2] x) (diffusionScaling t) (𝓝 (ρ.diffusion v t x))
  continuous_time (v) (x) : Continuous (fun t => ρ.diffusion v t x)
  add (v) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x) :
    ρ.diffusion v (s + t) x = ρ.diffusion v s (ρ.diffusion v t x)
  product (u v) {t : ℝ} (ht : 0 ≤ t) (x) :
    Tendsto (fun n : ℕ => dist
      ((ρ.diffusion u (t/n) ∘ ρ.diffusion v (t/n))^[n] x)
      ((ρ.diffusion (u+v) ((t/n)/2) ∘ ρ.diffusion (u-v) ((t/n)/2))^[n] x))
      atTop (𝓝 0)

namespace LimitLaws
variable {ρ} (h : ρ.LimitLaws)
include h

lemma tendsto_sqrt (v) {t : ℝ} (ht : 0 ≤ t) (x) :
    Tendsto (fun n : ℕ => (ρ.centeredStep v √(t/n))^[n] x) atTop (𝓝 (ρ.diffusion v t x)) := by
  have g := (h.tendsto_iterate_centeredStep v ht x).comp (tendsto_sqrt_diffusionScaling ht)
  exact g

lemma lipschitz (v) (t) : LipschitzWith 1 (ρ.diffusion v t) := by
  rw [← ρ.diffusion_max v t]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine le_of_tendsto' ((h.tendsto_sqrt v (le_max_right t 0) x).dist
    (h.tendsto_sqrt _ (le_max_right t 0) y)) (fun n => ?_)
  simpa using ((ρ.lipschitz_centeredStep v √(max t 0 / n)).iterate n).dist_le_mul x y

lemma continuous (v) : Continuous (Function.uncurry (ρ.diffusion v)) :=
  continuous_prod_of_continuous_lipschitzWith' _ _ (h.lipschitz v) (h.continuous_time v)

lemma diffusion_zero (v) (x) : ρ.diffusion v 0 x = x := by
  refine tendsto_nhds_unique (h.tendsto_sqrt _ le_rfl x) ?_
  simp [show ρ.centeredStep v 0 = id from funext (ρ.centeredStep_zero v)]

lemma diffusion_smul (v) (r : ℝ) (t) :
    ρ.diffusion (r • v) t = ρ.diffusion v (r^2 * t) := by
  suffices g : ∀ s : ℝ, 0 ≤ s → ρ.diffusion (r • v) s = ρ.diffusion v (r^2 * s) by
    rw [← ρ.diffusion_max, g _ (le_max_right ..), mul_max_of_nonneg _ _ (sq_nonneg _),
      mul_zero, ρ.diffusion_max]
  intro s hs
  have := diffusionScaling_neBot hs
  funext x
  apply tendsto_nhds_unique (h.tendsto_iterate_centeredStep _ hs x)
  simp_rw [ρ.centeredStep_smul]
  apply (h.tendsto_iterate_centeredStep v (mul_nonneg (sq_nonneg r) hs) x).comp
    (f := fun p : ℝ × ℕ => (r*p.1, p.2))
  have h0 : Tendsto (fun p : ℝ × ℕ => (p.1, (p.2:ℝ) * p.1^2)) (diffusionScaling s) (𝓝 (0, s)) :=
    tendsto_comap
  rw [nhds_prod_eq] at h0
  apply tendsto_diffusionScaling
  · simpa using h0.fst.const_mul r
  · exact (h0.snd.const_mul (r^2)).congr (fun _ => by ring)

lemma zero_diffusion (t) (x) : ρ.diffusion 0 t x = x := by
  simpa [h.diffusion_zero] using congrFun (h.diffusion_smul 0 0 t) x

/-- If flowing by u−v happens to be indistinguishable from flowing by u+v
along a trajectory of interest, the latter can also be computed via u and v. -/
lemma tendsto_trotter (u v) {t : ℝ} (ht : 0 ≤ t) {x}
    (hx : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ρ.diffusion (u-v) a (ρ.diffusion (u+v) b x) = ρ.diffusion (u+v) (a+b) x) :
    Tendsto (fun n : ℕ => (ρ.diffusion u (t/n) ∘ ρ.diffusion v (t/n))^[n] x)
      atTop (𝓝 (ρ.diffusion (u+v) t x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine (h.product u v ht x).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have eq (k : ℕ) :
      (ρ.diffusion (u+v) ((t/n)/2) ∘ ρ.diffusion (u-v) ((t/n)/2))^[k] x =
        ρ.diffusion (u+v) (k*(t/n)) x := by
    induction k with
    | zero => simp [h.diffusion_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.comp_apply, hx _ _ (by positivity)
        (by positivity), ← h.add _ (by positivity) (by positivity), Nat.cast_succ]
      ring_nf
  rw [eq, show (n:ℝ)*(t/n) = t by field_simp]

end LimitLaws

end IsometricUnitAction

/-- Assembly node. We use this universe level for the metric space since
the spaces of states in our application are large. -/
class HasExponentialWalkLimit : Prop where
  laws {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    {X : Type 1} [MetricSpace X] [Space X] [CompleteSpace X] [WSpace X]
    {ρ : IsometricUnitAction A X} (h : ρ.Compatible) : ρ.LimitLaws

end OAI.NumberTheory.Transcendence.IteratedPeriods
