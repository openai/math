module

public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI
public import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
public import OAI.NumberTheory.Langlands.Tensor.GapBlowupAPI.Blowup
public import OAI.NumberTheory.Langlands.Bose.Parallelogram
import OAI.NumberTheory.Langlands.Tensor.BitLink
import OAI.NumberTheory.Langlands.Tensor.CalculusChange
import OAI.NumberTheory.Langlands.Tensor.Curvature.Fan

/-!
# Curvature of tensor price spaces

We can extend spaces to have segments.
Then the fan argument applies: rigidity on sectors by magnifying and
using the parallelogram theorem; existence of tangents by magnifying
and taking limits; Busemann by price convexity.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Curvature

open Filter Topology Price

/-- Space carrying a (nonarchimedean) price, with segments. -/
def Admits (X : Type) [MetricSpace X] : Prop :=
  HasSegments X ∧ ∃ (K : Type) (_ : Field K) (p : Price X K) (τ : Tariff K),
    p.MetricLaw τ ∧ τ.side = 0

variable {X Y K : Type}

theorem realize [ExtensionAPI] [Field K] [Nonempty X] {p : Price X K} {τ}
    (hp : p.Law τ) (hna : τ.side = 0) :
    ∃ (Y : Type) (_ : MetricSpace Y), Admits Y ∧
      ∃ f : X → Y, ∀ x y, dist (f x) (f y) = p.gap τ x y := by
  obtain ⟨Y, _, _, hs, q, hq, f, rfl⟩ := hp.extension hna
  exact ⟨Y, inferInstance, ⟨hs, K, inferInstance, q, τ, hq, hna⟩,
    f, fun x y => by rw [along_gap, hq.gap_eq]⟩

namespace Admits

variable [MetricSpace X]

theorem busemann [PlacementAPI] (hx : Admits X) : Busemann X := by
  obtain ⟨seg, K, _, p, τ, hp, hna⟩ := hx
  constructor
  · intro x y t ht
    obtain ⟨z, hz⟩ := seg x y (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)
    exact ⟨z, ht, hz.1, hz.2⟩
  intro x y z x' y' z' t h h'
  let u := fun i : Bool => if i then x else x'
  let v := fun i : Bool => if i then y else y'
  let w := fun i : Bool => if i then z else z'
  have on (i) : On (u i) (v i) t (w i) := by cases i; exact h'; exact h
  have conv (b : Test Bool K) :
      p (Test.relabel w b) ≤
        ↑(1-t : ℝ) * p (Test.relabel u b) + ↑t * p (Test.relabel v b) := by
    induction b using Test.ind with | h A a =>
    rw [Test.relabel_mk, Test.relabel_mk, Test.relabel_mk]
    exact hp.eval_convex hna A a u v w (sub_nonneg.mpr h.mem.2) h.mem.1
      (sub_add_cancel ..)
      (fun i => by rw [hp.gap_eq, hp.gap_eq]; exact (on i).left)
      (fun i => by rw [hp.gap_eq, hp.gap_eq]; exact (on i).right)
  specialize conv (Test.bitLink true false)
  simp only [Test.relabel_bitLink, hp.bitLink_eq, hp.gap_eq, hna, add_zero,
    ← WithBot.coe_mul, ← WithBot.coe_add, WithBot.coe_le_coe] at conv
  apply le_of_mul_le_mul_right _ (Real.log_pos (show (1:ℝ) < 2 by norm_num))
  rw [add_mul, mul_assoc (1-t), mul_assoc t]
  exact conv

variable [GapBlowupAPI]

theorem magnify (hx : Admits X) (g : ℝ → Y → X) (d : Y → Y → ℝ)
    (lim : ∀ y z, Tendsto (fun r => r * dist (g r y) (g r z)) atTop (𝓝 (d y z))) :
    ∃ (L : Type) (_ : Field L) (q : Price Y L),
      q.Law .trivial ∧ ∀ y z, q.gap .trivial y z = d y z := by
  obtain ⟨_, K, _, p, τ, hp, hna⟩ := hx
  refine GapBlowupAPI.gap_blowup (fun r => p.along (g r)) (fun _ => hp.along _) hna
    tendsto_id d ?_
  simpa only [along_gap, hp.gap_eq]

variable [PlacementAPI]

theorem rigid (par : Bose.Parallelogram) (hx : Admits X) : Rigid X := by
  intro F s
  obtain ⟨g, lim⟩ := s.blowup hx.busemann
  obtain ⟨L, _, q, hq, eq⟩ := hx.magnify g (fun x y => speed F (x-y)) lim
  have flat : q.FlatGap .trivial :=
    { add := fun z x y => by rw [eq, eq, add_sub_add_left_eq_sub]
      smul := fun a x y => by rw [eq, eq, ← smul_sub, s.speed_smul hx.busemann] }
  simpa only [eq, zero_sub, speed_neg] using par hq rfl flat

variable [ExtensionAPI]

theorem tangent (hx : Admits X) (o : X) :
    ∃ (Y : Type) (_ : MetricSpace Y), Admits Y ∧
      ∃ f : X → ℝ → Y, Fan hx.busemann o f := by
  have : Nonempty X := ⟨o⟩
  let g (r) (a : X × ℝ) := hx.busemann.point o a.1 (max a.2 0 / r)
  have ex (a b) : ∃ d, Tendsto (fun r => r * dist (g r a) (g r b)) atTop (𝓝 d) :=
    hx.busemann.tangent_dist o a.1 b.1 (le_max_right ..) (le_max_right ..)
  choose d lim using ex
  obtain ⟨L, _, p, hp, eq⟩ := hx.magnify g d lim
  obtain ⟨Y, _, hy, f, hf⟩ := realize hp rfl
  refine ⟨Y, inferInstance, hy, fun x s => f (x, s), ?_⟩
  intro x y s t hs ht
  rw [hf, eq]
  simpa only [g, max_eq_left hs, max_eq_left ht] using lim (x, s) (y, t)

theorem cat (par : Bose.Parallelogram) (hx : Admits X)
    {x y z : X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hl : dist x z = b * dist x y) (hr : dist z y = a * dist x y) (w : X) :
    dist z w ^ 2 ≤ a * dist x w ^ 2 + b * dist y w ^ 2 - a*b*dist x y ^ 2 := by
  obtain ⟨Y, _, hy, f, hf⟩ := hx.tangent z
  exact hf.cat hy.busemann (hy.rigid par) ha hb hab ((dist_comm ..).trans hl) hr w

end Admits

public theorem curvatureProof [ExtensionAPI] [PlacementAPI] [GapBlowupAPI]
    (par : Bose.Parallelogram) : CurvatureAPI where
  gap_sq := by
    intro X K _ p τ hp hna x y z a b ha hb hab hl hr w
    have : Nonempty X := ⟨x⟩
    obtain ⟨Y, _, hy, f, eq⟩ := realize hp hna
    simp only [← eq] at hl hr ⊢
    exact hy.cat par ha hb hab hl hr _

end OAI.NumberTheory.Langlands.Tensor.Curvature
