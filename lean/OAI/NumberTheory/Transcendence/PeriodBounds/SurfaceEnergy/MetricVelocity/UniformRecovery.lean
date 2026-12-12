module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.ApproximationData

/-!
# Common bounds for recovery

*Arithmetic estimates* §C.9. See RoseTicker card.
Adapted from the Recovery spec.

Ultra: use one approximation anywhere in the same family of bundles
as a reference. For recovery of a field with Lipschitz bound L,
at each stage pay the worse of the reference's Lipschitz bound and
an absolute charge depending only on L.
Union: can simply preserve L on the nose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

open MetricMesh SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Set Filter
open scoped Topology NNReal
open Family

structure UltralimitRecovery.{u,v} : Prop where
  ultra {I : Type} [Finite I] (P : I → TestPiece)
      {J : Type u} (U : Ultrafilter J) (Y : J → Type v) [∀ j, MetricSpace (Y j)]
      [∀ j, Space (Y j)] [∀ j, CompleteSpace (Y j)] (o : ∀ j, Y j)
      (τ : ∀ j, Monodromy P (Y j)) (ρ : Monodromy P (UL U o))
      (h : ∀ i γ (x : ∀ j, Y j) a, UL.Lim x a → UL.Lim (fun j => τ j i γ (x j)) (ρ i γ a))
      (f : ∀ i, (P i).T → UL U o) (hf : ∀ i, Equivariant (ρ i) (f i))
      {L : ℝ≥0} (hl : FaceLip L (faces P f))
      {f₀ b} (refApprox : Approximations P U o τ f₀ b) :
    ∃ u, Approximations P U o τ f u ∧
      ∀ j K, FaceLip K (faces P (b j)) → FaceLip (max K (L + L + 1)) (faces P (u j))

structure DirectedRecovery.{u,v,w} : Prop where
  union {I : Type} [Finite I] (P : I → TestPiece)
      {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J]
      (Y : J → Type v) [∀ j, MetricSpace (Y j)]
      [∀ j, Space (Y j)] [∀ j, CompleteSpace (Y j)] [∀ j, Nonempty (Y j)]
      (X : Type w) [MetricSpace X] [Space X] [CompleteSpace X]
      (e : ∀ j, Y j → X) (he : ∀ j, Isometry (e j))
      (hm : Monotone (fun j => range (e j))) (hd : Dense (⋃ j, range (e j)))
      (τ : ∀ j, Monodromy P (Y j)) (ρ : Monodromy P X)
      (h : ∀ i γ j x, e j (τ j i γ x) = ρ i γ (e j x))
      (f : ∀ i, (P i).T → X) (hf : ∀ i, Equivariant (ρ i) (f i))
      {L : ℝ≥0} (hl : FaceLip L (faces P f)) :
    ∃ u : ∀ j i, (P i).T → Y j,
      (∀ j i, Equivariant (τ j i) (u j i)) ∧
      (∀ j, FaceLip L (faces P (u j))) ∧
      (∀ i, TendstoUniformly (fun j => e j ∘ u j i) (f i) atTop) ∧
      Tendsto (fun j => fieldEnergy P (u j)) atTop (𝓝 (fieldEnergy P f))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity
