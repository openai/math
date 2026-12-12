module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.LowerLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ChartLifts

/-!
# Strong approximation: specification

*Arithmetic estimates* §C.9. Existence in ultralimits, and case of (the completion
of) increasing unions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

open MetricMesh SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Set Filter
open scoped Topology NNReal

/-- A test piece and metric. Use with regular cover (or identity cover,
including on disconnected domains). -/
structure TestPiece where
  A : Type
  [finite : Finite A]
  S : Type
  [top : TopologicalSpace S]
  [sep : T2Space S]
  T : Type
  [top' : TopologicalSpace T]
  M : Mesh A
  p : A → ℂ → S
  g : Cloth A
  q : T → S
  lift : A → ℂ → T
  presents : M.Presents p
  smooth : Cloth.Smooth g
  regular : Reg q ∨ IsHomeomorph q
  lifts : Lifts p q lift

attribute [instance] TestPiece.finite TestPiece.top TestPiece.sep TestPiece.top'

namespace Family

-- Also permit several pieces, each with its own monodromy.
variable {I : Type} (P : I → TestPiece) {X : Type*}

def faces (f : ∀ i, (P i).T → X) : (Σ i, (P i).A) → ℂ → X :=
  fun ia => f ia.1 ∘ (P ia.1).lift ia.2

variable [MetricSpace X]

def fieldEnergy (f : ∀ i, (P i).T → X) : ℝ :=
  total patch (fun ia => (P ia.1).g ia.2) (faces P f)

abbrev Monodromy (Y : Type*) [MetricSpace Y] :=
  ∀ i, deck (P i).q →* (Y ≃ᵢ Y)

section

variable {J : Type*} {Y : J → Type*} [∀ j, MetricSpace (Y j)]
variable (U : Ultrafilter J) (o : ∀ j, Y j)
variable (τ : ∀ j, Monodromy P (Y j))

structure Approximations (f : ∀ i, (P i).T → UL U o) (u : ∀ j i, (P i).T → Y j) : Prop where
  equivariant : ∀ j i, Equivariant (τ j i) (u j i)
  lip : ∀ j, ∃ L, FaceLip L (faces P (u j))
  bound : ∃ L, ∀ᶠ j in U, FaceLip L (faces P (u j))
  -- Convergence as in PeriodRelations UL.LimC
  uniform (i : I) (x : (P i).T) (xs : J → (P i).T) (h : Tendsto xs U (𝓝 x)) :
    UL.Lim (fun j => u j i (xs j)) (f i x)
  tendsto : Tendsto (fun j => fieldEnergy P (u j)) U (𝓝 (fieldEnergy P f))
  -- The common bound can hold globally as well when the monodromies are
  -- globally bounded at o (in particular for ordinary maps); or when
  -- there's any family of fields with global common Lipschitz bound.
  bound_all :
    ((∀ i γ, ∃ C : ℝ, ∀ j, dist (o j) (τ j i γ (o j)) ≤ C) ∨
      (∃ (v : ∀ j i, (P i).T → Y j), (∀ j i, Equivariant (τ j i) (v j i)) ∧
        ∃ L, ∀ j, FaceLip L (faces P (v j)))) →
      ∃ L, ∀ j, FaceLip L (faces P (u j))

end

end Family

open Family

structure Recovery.{u,v,w} : Prop where
  ultra {I : Type} [Finite I] (P : I → TestPiece)
      {J : Type u} (U : Ultrafilter J) (Y : J → Type v) [∀ j, MetricSpace (Y j)]
      [∀ j, Space (Y j)] [∀ j, CompleteSpace (Y j)] (o : ∀ j, Y j)
      (τ : ∀ j, Monodromy P (Y j)) (ρ : Monodromy P (UL U o))
      (h : ∀ i γ (x : ∀ j, Y j) a, UL.Lim x a → UL.Lim (fun j => τ j i γ (x j)) (ρ i γ a))
      (f : ∀ i, (P i).T → UL U o) (hf : ∀ i, Equivariant (ρ i) (f i))
      {L : ℝ≥0} (hl : FaceLip L (faces P f)) :
    ∃ u, Approximations P U o τ f u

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
      (∃ K, ∀ j, FaceLip K (faces P (u j))) ∧
      (∀ i, TendstoUniformly (fun j => e j ∘ u j i) (f i) atTop) ∧
      Tendsto (fun j => fieldEnergy P (u j)) atTop (𝓝 (fieldEnergy P f)) ∧
      ∃ b : ℕ → J,
        (∀ i, TendstoUniformly (fun n => e (b n) ∘ u (b n) i) (f i) atTop) ∧
        Tendsto (fun n => fieldEnergy P (u (b n))) atTop (𝓝 (fieldEnergy P f))

  uniform_iff (P : TestPiece)
      {J : Type u} (U : Ultrafilter J) (Y : J → Type v) [∀ j, MetricSpace (Y j)]
      (o : ∀ j, Y j)
      (τ : ∀ j, deck P.q →* (Y j ≃ᵢ Y j)) (ρ : deck P.q →* (UL U o ≃ᵢ UL U o))
      (h : ∀ γ (x : ∀ j, Y j) a, UL.Lim x a → UL.Lim (fun j => τ j γ (x j)) (ρ γ a))
      (f : P.T → UL U o) (hf : Equivariant ρ f)
      (u : ∀ j, P.T → Y j) (hu : ∀ᶠ j in U, Equivariant (τ j) (u j))
      {L : ℝ≥0} (hl : ∀ᶠ j in U, FaceLip L (fun a => u j ∘ P.lift a)) :
    (∀ x (xs : J → P.T), Tendsto xs U (𝓝 x) → UL.Lim (fun j => u j (xs j)) (f x)) ↔
      ∀ a, ∀ z ∈ patch, UL.Lim (fun j => u j (P.lift a z)) (f (P.lift a z))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity
