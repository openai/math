module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Broadcast
public import OAI.NumberTheory.Langlands.Tensor.Branching.Cube
public import OAI.NumberTheory.Langlands.Tensor.Branching.Flatten
import OAI.NumberTheory.Langlands.Tensor.WidthBasic
import OAI.NumberTheory.Langlands.Tensor.GaussianMore
import Mathlib.Probability.Distributions.Gaussian.Fernique
import OAI.NumberTheory.Langlands.Tensor.Move

/-!
# Capacity on cube corners

Combining the contraction gauge, flattening and the supporting
inequality gives, with a selector of small rate, broadcasts of
nearly full value.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Finset Classical Price

@[expose] public def count (n : ℕ) := Fintype.card (Vertex n)

public theorem count_pos (n) : 0 < count n := Fintype.card_pos

open ProbabilityTheory MeasureTheory in
private theorem width_bound (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C, ∀ s : Finset E, (∀ x ∈ s, ‖x‖ ≤ 1) → meanWidth s ≤ C := by
  borelize E
  refine ⟨Real.sqrt (2*Real.pi) * (∫ u : E, ‖u‖ ∂(stdGaussian E)),?_⟩
  intro s hs
  rw [meanWidth_eq]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (integrable_suppFun _) (IsGaussian.integrable_id (μ := stdGaussian E)).norm (fun u => ?_)) (Real.sqrt_nonneg _)
  simpa using (le_abs_self _).trans (abs_suppFun_le zero_le_one hs u)

private theorem relabel_eq {X Y K : Type} [Field K] (p : Price X K) (f : Y → X)
    (z : Test Y K) : p.along f z = p (Test.relabel f z) := by
  induction z using Test.ind with
  | _ A t => rw [Test.relabel_mk]; exact along_eval ..

variable [CurvatureAPI] [PlacementAPI] [ExtensionAPI] [WidthAPI]

variable {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
include hn

private theorem lower
    {q : Price (Space n ⊕ Vertex n) K}
    (hq : q.Law .trivial)
    (iso : ∀ x : Space n, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      q.gap .trivial (.inl x) (.inl y) = dist x y) :
    2*n*(count n : ℝ) ≤
      (count n : ℝ) * q.width .trivial (auxSites 0 (Vertex n)) +
      2*n*∑ v, q.gap .trivial (.inl (dir v)) (.inr v) := by
  obtain ⟨F,_,_,_,j,z,d,w⟩ := flatten (convex_closedBall (0 : Space n) 1)
    (by simp) hq (f:=Sum.inl) (by simpa) Sum.inr
  have a (v : Vertex n) := d (dir v) (by simp [norm_dir hn]) v
  have b := cube meanWidth (fun _ _ _ => meanWidth_mono) (fun _ _ => meanWidth_add)
    meanWidth_pair (fun s R => meanWidth_image_isometry R.toLinearIsometry s) hn j z
  have l := w.trans (hq.width_mono rfl (show _ ⊆ auxSites 0 (Vertex n)
    by intro x; simp [auxSites]; tauto))
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at b
  have u := sum_le_sum (s:=univ) (fun v _ => a v)
  unfold count
  linear_combination b + (Fintype.card (Vertex n) : ℝ) * l + 2*(n:ℝ)*u

/-- A broadcast on the embedded cube with a small control alphabet.

For each arbitrarily large bit granularity D, bundle multiplier m
and selector alphabet σ, terminal alphabet δ with
* selector bits = N * D * m
* terminal bits = 2n * D * m for each terminal
* value exceeds (total terminal bits) * r for given r < log 2. -/
public theorem capacity [GaugeAPI] {X : Type} {p : Price X K}
    (hp : p.Law .trivial) (e : Space n → X)
    (iso : ∀ x y, p.gap .trivial (e x) (e y) = dist x y)
    (D : ℕ) (hD : 0 < D) (r : ℝ) (hr : r < Real.log 2) :
    ∃ m : ℕ, 0 < m ∧
    ∃ (σ δ : Type) (_ : Fintype σ) (_ : Fintype δ)
      (v : Vertex n → σ → δ → K),
      Fintype.card σ = 2 ^ (count n * D * m) ∧
      Fintype.card δ = 2 ^ (2*n * D * m) ∧
      ↑(count n * (2*n * D * (m:ℝ)) * r) < p (broadcast (e 0) (e ∘ dir) v) := by
  let f (x : Space n) := if ‖x‖ ≤ 1 then x else 0
  let g := e ∘ f
  obtain ⟨C,hC⟩ := width_bound (Space n)
  have hc (s) : (p.along g).width .trivial s ≤ C := by
    rw [←along_along,along_width,(hp.along e).width_eq rfl (by simpa [along_gap])]
    refine hC _ ?_
    intro x hx
    obtain ⟨y,-,rfl⟩ := mem_image.mp hx
    by_cases hy : ‖y‖ ≤ 1 <;> simp [f,hy]
  let s := count n * D
  let d := 2*n * D
  have pos : 0 < count n := count_pos _
  have pd : 0 < d := by dsimp [d]; positivity
  let base := (count n : ℝ) * d * r
  have hlow (q : Price (Space n ⊕ Vertex n) K) (hq : q.Law .trivial)
      (he : ∀ z, q (Test.relabel Sum.inl z) = p.along g z) :
      base <
      q.width .trivial (auxSites 0 (Vertex n)) * Real.log (Nat.card (Fin (2^s))) +
        (∑ i, q.gap .trivial (.inl (dir i)) (.inr i)) * Real.log (Nat.card (Fin (2^d))) := by
    have eq : q.along Sum.inl = p.along g := by
      funext z
      rw [relabel_eq,he]
    have iso' (x : Space n) (hx : ‖x‖ ≤ 1) (y : Space n) (hy : ‖y‖ ≤ 1) :
        q.gap .trivial (.inl x) (.inl y) = dist x y := by
      rw [←along_gap,eq,along_gap]
      simp [g,f,hx,hy,iso]
    refine (mul_lt_mul_of_pos_left hr (show 0 < (count n : ℝ) * d by positivity)).trans_le ?_
    simp only [Nat.card_eq_fintype_card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
      Real.log_pow,s,d,Nat.cast_mul]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linear_combination ((D:ℝ)*Real.log 2) * lower hn hq iso'
  obtain ⟨m,hm,v,h⟩ := broadcast_capacity (0:Space n) dir (hp.along g) hc base hlow
  refine ⟨m,hm,_,_,inferInstance,inferInstance,v,by simp [s,pow_mul],
    by simp [d,pow_mul],?_⟩
  have ge : g ∘ dir = e ∘ dir := by funext v; simp [g,f,norm_dir hn]
  rw [relabel_eq,relabel_broadcast,ge,show g 0=e 0 by simp [g,f]] at h
  rwa [show _ = count n * (2*n * D * (m:ℝ)) * r from
    (show (m:ℝ)*base = _ by dsimp [base,d]; push_cast; ring)] at h

end OAI.NumberTheory.Langlands.Tensor.Branching
