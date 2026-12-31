module

public import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.API
import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Rift.SlitTouch
import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Rift.SlitEdge
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination

/-!
# Splitting a little ray leaving a sensor

Let `w(h)` denote the sensor (product of longitude anchors with
parameters `h`, in a finite box). From such a state towards a
possibly non-product digit `x`, we want to split the initial motion
into rows, to first order. See proposition `Slit` in
`API.lean` for the precise statement including hypotheses
(emissions and cap constraints). Here's why it works:

* File `Rift.SlitTouch` + lemma `slack`: on a dense set of sensor parameters, the squared
  distance f(h) = d(w(h),x)² has a touch test, so the sum of forward
  differences with step t in each axis isn't too high. The test includes
  a backwards diagonal difference; this gives the bound in terms of
  **longitude**, since diagonal shift is just warming:

      ∑ᵢ Δᵢ f ≤ 2t (lon w(h) - lon x) + δ t

  for a suitable t > 0 given any δ > 0.
* File `Rift.SlitEdge` + lemma `slope`: on a short segment (fraction s > 0), we take row
  quotient grades. Each grade contraction against a forward-shifted
  sensor gives a **lower** bound on that row's forward difference
  (plus a term of order s). Indeed squared distance to the shifted
  sensor is bounded above by CAT, but in the grade it becomes squared
  distance to an anchor, hence quadratic in t with leading term and
  longitude coefficient explicit. Cancelling the leading-size terms,
  for row grade yᵢ and anchor wᵢ = anchor(hᵢ),

      s Δᵢ f + s² f ≥ 2t (lon wᵢ - lon yᵢ).

* Adding up and taking s tiny *after* t, the cost in longitude of
  passing to the product of row grades is small compared with s.
  This gives small metric cost too by the emission sandwich
  (`motion`).
-/

open OAI.NumberTheory.Langlands Lab EN

namespace OAI.NumberTheory.Langlands.LatticeModifications.RaySteam

noncomputable section

set_option autoImplicit false

namespace Rift

variable {H : Geo finiteKit} {I : Type} [Fintype I] {h : I → ℝ} {s : ℝ}

section

variable {A : Lab finiteKit} {D : I → Lab finiteKit}
variable (p : Parts A D) (x : State H A)

private abbrev F (h : I → ℝ) := dist (sensor H p h) x ^ 2

private lemma cont : Continuous (F p x) := by
  have c : Continuous (sensor H p) :=
    continuous_iff_continuousAt.mpr (fun _ => tendsto_tensPi p
      (fun i => (continuous_apply i).continuousAt.tendsto.anchor ..))
  exact (c.dist continuous_const).pow 2

variable [DecidableEq I]

private lemma slack (hf : Touch (F p x) h) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧
      ∑ i, (F p x (step h i t) - F p x h) ≤
        2*t * (lon (sensor H p h) - lon x) + δ*t := by
  obtain ⟨t,ht,d⟩ := hf δ hd
  have eq : sensor H p (fun j => h j - t) = warm (sensor H p h) (-t) := by
    simp only [sensor, warm_tensPi, warm_anchor, sub_eq_add_neg]
  refine ⟨t,ht,?_⟩
  unfold F at *
  rw [eq, dist_warm_sq] at d
  linear_combination d + t^2 * rate_nonneg H A

variable (t : ℝ)

private lemma d_step (i : I) :
    dist (sensor H p h) (sensor H p (step h i t)) ^ 2 = t^2 * rate H (D i) := by
  rw [sensor, sensor, dist_tensPi, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [step, ↓reduceIte]
    rw [← warm_anchor, dist_comm, dist_warm_self_sq]
  · intro j _ ne
    simp [step,ne]

private lemma slope (hs : 0 ≤ s) (su : s ≤ 1) (i : I) {y : State H (D i)}
    (hy : ∀ k, dist (anchor H _ (k i)) y ≤
      dist (sensor H p k) (interp (sensor H p h) x s)) :
    2*t * (lon (anchor H (D i) (h i)) - lon y) ≤
      s * (F p x (step h i t) - F p x h) + s^2 * F p x h := by
  have d := dist_interp_sq_le (sensor H p h) x (sensor H p (step h i t)) hs su
  rw [d_step, dist_comm x, dist_comm (interp ..)] at d
  have c := ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hy _)).trans d
  rw [show step h i t i = h i + t by simp [step], ← warm_anchor, dist_warm_sq] at c
  unfold F
  linear_combination c + sq_nonneg (dist (anchor H _ (h i)) y) +
    (s*t^2) * rate_nonneg H (D i)

open _root_.Filter Topology

private lemma loss (hf : Touch (F p x) h) {δ a : ℝ} (hd : 0 < δ) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    ∃ s ∈ Set.Ioc (0:ℝ) a,
      let z := interp (sensor H p h) x s
      ∀ y : ∀ i, State H (D i),
      (∀ i k, dist (anchor H _ (k i)) (y i) ≤ dist (sensor H p k) z) →
      lon z - lon (tensPi p y) ≤ δ*s := by
  obtain ⟨t,ht,b⟩ := slack p x hf hd
  have sm : ∀ᶠ s : ℝ in 𝓝 0, Fintype.card I * (s * F p x h) ≤ δ*t :=
    (show Continuous (fun s => Fintype.card I * (s * F p x h)) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simpa using mul_pos hd ht))
  have near : ∀ᶠ s in 𝓝[>] 0, s ∈ Set.Ioc 0 a := Ioc_mem_nhdsGT ha.1
  obtain ⟨s, hs, sm⟩ := (near.and (sm.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨s, hs, ?_⟩
  dsimp only
  intro y hy
  have hs0 := hs.1.le
  have su := hs.2.trans ha.2
  have d := Finset.sum_le_sum (s := Finset.univ) (fun i _ => slope p x t hs0 su i (hy i))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at d
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  rw [lon_interp _ _ hs0 su, lon_tensPi]
  simp only [sensor, lon_tensPi] at b ⊢
  linear_combination d + s*b + s*sm

end

end Rift

open Rift

public theorem slit : Slit := by
  classical
  intro I _ D H w T x g hT cx ex
  let p := Parts.fpi (labels D)
  have := g.control
  have := g.split
  refine (touch (cont p x) hT).trans (closure_mono ?_)
  rintro h ⟨hh,hf⟩
  refine ⟨hh, ?_⟩
  intro a ha ε hε
  obtain ⟨s,hs,sl⟩ := loss p x hf (δ := ε^2/T) (by positivity) ha
  have sp := hs.1
  obtain ⟨y,cy,dy,hy⟩ := motion (Parts.isAdd_fpi D) cx ex hh sp.le (hs.2.trans ha.2)
  refine ⟨s, hs, fun i => warm (y i) (-((1-s)*h i)), fun i => ?_, ?_⟩
  · rw [show s*T = (1-s)*h i + s*T + (-((1-s)*h i)) by ring]
    simpa only [add_neg_cancel] using (cy i).warm (-((1-s)*h i))
  · simp only [warm_warm_neg]
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    refine dy.trans ((mul_le_mul_of_nonneg_left (sl y hy) (by positivity)).trans_eq ?_)
    field_simp

end

end OAI.NumberTheory.Langlands.LatticeModifications.RaySteam
