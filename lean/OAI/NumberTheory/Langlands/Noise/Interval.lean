module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.Geometry.Langlands.CAT0Products
import OAI.NumberTheory.Langlands.CAT0Mean
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.LinearCombination

/-!
# Interval barycenter

Analogue of `CAT0Mean` integrating continuous functions on a bounded interval.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Interval

open Geometry.Langlands

open Set _root_.Filter Topology intervalIntegral

variable {X : Type*} [MetricSpace X]

/-- Increment in the energy functional contributed by a single sample point `x`. -/
@[expose]
def delta (p q x : X) : ℝ := dist x q ^ 2 - dist x p ^ 2

@[fun_prop]
lemma continuous_delta (p q : X) : Continuous (delta p q) := by
  unfold delta
  fun_prop

lemma delta_le [CAT0 X] (p q x y : X) :
    delta p q x - delta p q y ≤ 2 * dist p q * dist x y := by
  unfold delta
  linear_combination CAT0.quadrilateral x y p q

private def energy (a b : ℝ) (f : ℝ → X) (p : X) : ℝ :=
  ∫ t in a..b, dist (f t) p ^ 2

/-- Metric barycenter of a continuous curve on a nondegenerate interval
(default elsewhere). -/
def center (a b : ℝ) (f : ℝ → X) : X :=
  letI : Nonempty X := ⟨f a⟩
  Classical.epsilon fun p => ∀ q,
    energy a b f p + (b-a) * dist p q ^ 2 ≤ energy a b f q

variable {a b : ℝ} {f g : ℝ → X}

private lemma continuous_energy (hf : Continuous f) :
    Continuous (energy a b f) :=
  continuous_parametric_intervalIntegral_of_continuous'
    (((hf.comp continuous_snd).dist continuous_fst).pow 2) a b

private lemma strong_energy [CAT0 X] (h : a < b) (hf : Continuous f) :
    StrongGeoConvexOn (b-a) univ (energy a b f) := by
  refine ⟨geoConvex_univ, fun p _ q _ t ht ht' => ?_⟩
  have H : energy a b f (interp p q t) ≤
      ∫ u in a..b, (1-t)*dist (f u) p^2 + t*dist (f u) q^2 - t*(1-t)*dist p q^2 := by
    apply integral_mono_on h.le
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    intro u _
    simpa only [dist_comm _ (f u)] using dist_interp_sq_le p q (f u) ht ht'
  rw [integral_sub, integral_add, integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul] at H
  · simpa only [energy, mul_assoc] using H
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma energy_sub (hf : Continuous f) (p q) :
    energy a b f q - energy a b f p = ∫ t in a..b, delta p q (f t) :=
  (integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).symm

variable [CAT0 X] [CompleteSpace X]

private lemma variance (h : a < b) (hf : Continuous f) :
    ∀ q, energy a b f (center a b f) + (b-a) * dist (center a b f) q ^ 2 ≤ energy a b f q := by
  obtain ⟨p,-,hp⟩ := (strong_energy h hf).exists_min (sub_pos.mpr h) isClosed_univ.isComplete
    ⟨f a, trivial⟩ (continuous_energy hf).continuousOn
    ⟨0, fun _ _ => integral_nonneg h.le fun _ _ => sq_nonneg _⟩
  let : Nonempty X := ⟨f a⟩
  exact Classical.epsilon_spec (p := fun x => ∀ q, energy a b f x +
    (b-a) * dist x q ^ 2 ≤ energy a b f q) ⟨p,fun q => hp q trivial⟩

private lemma min_energy (h : a < b) (hf : Continuous f) (q) :
    energy a b f (center a b f) ≤ energy a b f q :=
  (le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr h).le (sq_nonneg _))).trans
    (variance h hf q)

private lemma eq_of_le (h : a < b) (hf : Continuous f) (q)
    (hq : energy a b f q ≤ energy a b f (center a b f)) :
    center a b f = q := by
  by_contra hn
  have hp := mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero (dist_ne_zero.mpr hn))
  exact (lt_add_of_pos_right _ hp).not_ge ((variance h hf q).trans hq)

lemma compare (h : a < b) (hf : Continuous f) (hg : Continuous g) {E : ℝ} (he : 0 ≤ E)
    (hb : ∀ p q, (∫ t in a..b, delta p q (f t)) - (∫ t in a..b, delta p q (g t))
      ≤ 2 * dist p q * E) :
    (b-a) * dist (center a b f) (center a b g) ≤ E := by
  let p := center a b f
  let q := center a b g
  change (b-a) * dist p q ≤ E
  rcases dist_nonneg (x := p) (y := q) |>.eq_or_lt with hz|hp
  · rwa [← hz, mul_zero]
  apply (mul_le_mul_iff_right₀ hp).mp
  have e := hb p q
  rw [← energy_sub hf, ← energy_sub hg] at e
  have v₁ : energy a b f p + (b-a) * dist p q ^ 2 ≤ energy a b f q := variance h hf q
  have v₂ : energy a b g q + (b-a) * dist q p ^ 2 ≤ energy a b g p := variance h hg p
  rw [dist_comm] at v₂
  linear_combination (v₁ + v₂ + e)/2

lemma contraction (h : a < b) (hf : Continuous f) (hg : Continuous g) :
    (b-a) * dist (center a b f) (center a b g) ≤ ∫ t in a..b, dist (f t) (g t) := by
  refine compare h hf hg (integral_nonneg h.le (fun _ _ => dist_nonneg)) (fun p q => ?_)
  have cf := (continuous_delta p q).comp hf
  have cg := (continuous_delta p q).comp hg
  simp only [Function.comp_def] at cf cg
  rw [← integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    ← integral_const_mul]
  apply integral_mono_on h.le
  · exact (cf.sub cg).intervalIntegrable _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  exact fun _ _ => delta_le ..

lemma dist_le (h : a < b) (hf : Continuous f) (hg : Continuous g)
    {r : ℝ} (hr : ∀ t ∈ Icc a b, dist (f t) (g t) ≤ r) :
    dist (center a b f) (center a b g) ≤ r := by
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp
  have H := (contraction h hf hg).trans
    (integral_mono_on h.le ((hf.dist hg).intervalIntegrable ..) intervalIntegrable_const hr)
  rwa [integral_const, smul_eq_mul] at H

lemma continuous {T : Type*} [TopologicalSpace T] (h : a < b)
    {f : T → ℝ → X} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => center a b (f x)) := by
  have cf x : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  let r y := ∫ t in a..b, dist (f y t) (f x t)
  have cr : Continuous r := continuous_parametric_intervalIntegral_of_continuous'
    (hf.dist ((cf x).comp continuous_snd)) a b
  have e : r x = 0 := by simp [r]
  have t := (cr.tendsto x).div_const (b-a)
  rw [e, zero_div] at t
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun y => (le_div_iff₀' (sub_pos.mpr h)).mpr (contraction h (cf y) (cf x))) t

lemma mem (h : a < b) (hf : Continuous f)
    {s : Set X} (hs : GeoConvex s) (hc : IsClosed s) (hx : ∀ t ∈ Icc a b, f t ∈ s) :
    center a b f ∈ s := by
  have p := hs.isGeoProj hc.isComplete ⟨_, hx a ⟨le_rfl,h.le⟩⟩ (center a b f)
  rw [eq_of_le h hf (geoProj s (center a b f))]
  · exact p.mem
  apply integral_mono_on h.le
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  intro t ht
  rw [dist_comm, dist_comm (f t)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (p.obtuse _ (hx t ht))

lemma const (h : a < b) (x : X) : center a b (fun _ => x) = x :=
  mem h continuous_const (geoConvex_singleton x) isClosed_singleton fun _ _ => rfl

variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y]

lemma map (h : a < b) (hf : Continuous f) {T : X → Y} (hT : Isometry T) :
    T (center a b f) = center a b (fun t => T (f t)) := by
  have hs : GeoConvex (range T) := by
    rw [← image_univ]
    exact geoConvex_univ.image_isometry (fun _ _ _ _ => hT.dist_eq ..)
  have hc := hT.isUniformInducing.isComplete_range.isClosed
  have hg : Continuous fun t => T (f t) := hT.continuous.comp hf
  obtain ⟨q,hq⟩ := mem h hg hs hc fun t _ => ⟨_,rfl⟩
  refine Eq.symm (eq_of_le h hg _ ?_)
  rw [← hq]
  simp only [energy, hT.dist_eq]
  exact min_energy h hf q

open WithLp

lemma prod (h : a < b) (hf : Continuous f) {g : ℝ → Y} (hg : Continuous g) :
    center a b (fun t => toLp 2 (f t, g t)) = toLp 2 (center a b f, center a b g) := by
  have hfg : Continuous fun t => toLp 2 (f t, g t) :=
    (prod_continuous_toLp ..).comp (hf.prodMk hg)
  have E (p) : energy a b (fun t => toLp 2 (f t, g t)) p =
      energy a b f p.fst + energy a b g p.snd := by
    simp only [energy, dist_sq_prodLp]
    change (∫ t in a..b, dist (f t) p.fst ^ 2 + dist (g t) p.snd ^ 2) = _
    exact integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  apply eq_of_le h hfg
  rw [E,E]
  exact add_le_add (min_energy h hf _) (min_energy h hg _)

end OAI.NumberTheory.Langlands.Noise.Interval
