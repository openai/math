module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric Function.Periodic
open scoped Topology NNReal UpperHalfPlane Real

universe u

/-- Data for welding. Constants `A` for speed, `A'` for error relative to `O`
on the core, `B` for the extra energy per unit width. `Q`: reference. -/
structure CuspCorrectionData {X : Type u} [MetricSpace X] [Space X] [WSpace X] {D : Type}
    {R : LevelThreeModel} {r : Roof R.p} (s : LevelThreeCuspData R r)
    (gate : ℍ → X ≃ᵢ X) (P : D → X) (H A A' B : ℝ) where
  high : 1 ≤ H
  speed_const : 0 ≤ A
  error_const : 0 ≤ A'
  extra_const : 0 ≤ B
  Q : D → X
  O : D → X
  L : ℝ
  length_pos : 0 < L
  ray : s.I → D → ℝ → X
  a : s.I → D → ℝ
  speed_pos : ∀ i d, 0 ≤ a i d
  speed : ∀ i d, a i d ≤ A
  zero : ∀ i d, ray i d 0 = Q d
  dist_ray : ∀ i d, ∀ x, 0 ≤ x → ∀ y, 0 ≤ y →
    dist (ray i d x) (ray i d y) = a i d * |x - y|
  extra : ∀ i d,
    dist (P d) (ray i d L) ^ 2 - dist (Q d) (ray i d L) ^ 2 ≤ 2 * L * B
  error : ∀ d τ, inCore (H + 2) τ → dist (gate τ (Q d)) (O d) ≤ A'
  tail : s.I → D → ℂ → X
  tail_eq : ∀ i d (τ : ℍ), H ≤ τ.im →
    tail i d (qParam (s.w i) τ) = gate (s.β i • τ) (ray i d (τ.im - H))
  tail_w : ∀ i d, WHolo (tail i d) (ball 0 1)
  tail_lip : ∀ i, ∀ z ∈ ball (0 : ℂ) 1,
    ∃ U ∈ 𝓝 z, ∃ C, ∀ d, LipschitzOnWith C (tail i d) U
  gate_inv : ∀ τ τ', r.q τ = r.q τ' → gate τ = gate τ'
  gate_w : ∀ τ, WMap (gate τ)
  ref_lip : ∀ z : ℂ, 0 < z.im →
    ∃ U ∈ 𝓝 z, ∃ C, ∀ d,
      LipschitzOnWith C (fun t => gate (UpperHalfPlane.ofComplex t) (Q d)) U
  back_lip : ∀ z : ℂ, 0 < z.im →
    ∃ U ∈ 𝓝 z, ∃ C, ∀ d,
      LipschitzOnWith C (fun t => (gate (UpperHalfPlane.ofComplex t)).symm (O d)) U
  K : D → Set X
  closed : ∀ d, IsClosed (K d)
  convex : ∀ d, ∀ x ∈ K d, ∀ y ∈ K d, ∀ t, chord x y t ∈ K d
  stable : ∀ d, WClosed (K d)
  P_mem : ∀ d, P d ∈ K d
  Q_mem : ∀ d, Q d ∈ K d
  ray_mem : ∀ i d, ∀ t ∈ Icc 0 (L + 3), ray i d t ∈ K d
  back_mem : ∀ d τ, inCore (H + 3) τ → (gate τ).symm (O d) ∈ K d
  regular : ∀ z : ℂ, 0 < z.im →
    ∃ U ∈ 𝓝 z, ∃ C t : ℝ≥0, 0 < t ∧ ∀ d, ∀ x ∈ K d,
      HolderOnWith C t (fun z => gate (UpperHalfPlane.ofComplex z) x) U
  action : ∀ d (U : Set ℂ), IsOpen U → (∀ z ∈ U, 0 < z.im) →
    ∀ f, WHolo f U → MapsTo f U (K d) →
    WHolo (fun z => gate (UpperHalfPlane.ofComplex z) (f z)) U

class Weld : Prop where
  weld {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
      [DiskSpace X] [PureSpace X] [Nonempty X] {D : Type}
      {R : LevelThreeModel} {r : Roof R.p} {s : LevelThreeCuspData R r}
      {gate : ℍ → X ≃ᵢ X} {P : D → X} {H A A' B : ℝ}
      (data : CuspCorrectionData s gate P H A A' B) :
    ∃ ψ : D → r.cap.X → X,
      (∀ d, Hold (ψ d)) ∧
      (∀ (c : Tile r.cap.X) (z : ℂ), z ∈ c.source →
        ∃ U ∈ 𝓝 z, ∃ C t : ℝ≥0, 0 < t ∧ ∀ d, HolderOnWith C t (ψ d ∘ c) U) ∧
      (∃ M, ∀ d x y, dist (ψ d x) (ψ d y) ≤ M) ∧
      (∀ d τ, inCore H τ → ψ d (r.cap.ι (r.q τ)) = gate τ (P d)) ∧
      (∀ d, cost (ψ d) ≤ ENNReal.ofReal
        (((A' + 2 * A)^2 * π^2 + 4 * A^2 + B) * ∑ i, (s.w i : ℝ)))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
