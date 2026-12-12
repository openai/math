module

public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PadicPhases
public import OAI.NumberTheory.Transcendence.VolumeComparison.Tint

/-!
# The p-adic finite-polynomial maximum principle;
# application to series

For comparison in *p-adic Schanuel* §8.

`Mark` is the finite-polynomial maximum principle along a tuple of
generic phases.
`Flow` says this suffices to attain all suprema for arbitrary
series at once, at any polyradii (by absorbing scalars), even
without any hypothesis on convergence (tsum = 0 if divergence).
Supremum attainment is by the given unit sequences and with
equality to the lifted-field evaluation price.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice PeriodBounds Tensor Puiseux PriceSelection
open Filter Topology MeasureTheory

variable {p : ℕ} [Fact p.Prime]
  {I J : Type} [Fintype J] {u : Ultrafilter I} {seq : I → J → ℂ_[p]}

/-- Finite-polynomial maximum principle. -/
def Mark (seq : I → J → ℂ_[p]) (u : Ultrafilter I) : Prop :=
  ∀ {t : ℝ} (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ_[p] t)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    {N : Type} (c : N → X → ℂ_[p]) (m : N → J → ℤ) (s : Finset N),
    let F z x := ∑ n ∈ s, c n x * mon z (m n)
    ∀ (z : J → ℂ_[p]), (∀ j, ‖z j‖ = 1) →
      ∀ r, (∀ᶠ i in u, P.ρ L (F (seq i)) ≤ r) → P.ρ L (F z) ≤ r

/-- The marks we will use. -/
def Paint : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup] (g : Fountain p)
    {J : Type} [Fintype J] (slot : J → ℕ), Function.Injective slot →
    Mark (fun b j => g.seq (slot j) (g.slot (slot j) b)) g.ultra

variable [PadicSchanuel.LocalWeights.HasFullValueGroup]

/-- Lifted-field tuple with the finite-polynomial maximum principle. -/
structure Ringlet (seq : I → J → ℂ_[p]) (D : LocalUltralimit p u) (phase : J → SpreadDescent) : Prop where
  unit : ∀ i j, ‖seq i j‖ = 1
  mark : Mark seq u
  rel : ∀ j, D.R ((WithAbs.equiv _) (phase j)) (fun i => seq i j)

/-- Componentwise series. For unit torus inputs. -/
def run {N X : Type} (c : N → X → ℂ_[p]) (m : N → J → ℤ)
    (z : J → ℂ_[p]) (x : X) : ℂ_[p] :=
  ∑' n, c n x * mon z (m n)

/-- Same series at a lift. -/
def lift {N X : Type} (c : N → X → ℂ_[p]) (m : N → J → ℤ)
    (D : LocalUltralimit p u) (phase : J → SpreadDescent) (x : X) : ℂ :=
  (WithAbs.equiv _) (∑' n, glaze D.lift (c n x) * mon phase (m n))

/-- Supremum attained as limit. -/
structure Hit {T : Type} {I : Type} (u : Ultrafilter I) (s : Set T) (seq : I → T)
    (f : T → ℝ) (r : ℝ) : Prop where
  mem : ∀ i, seq i ∈ s
  upper : ∀ z ∈ s, f z ≤ r
  lim : Tendsto (f ∘ seq) u (𝓝 r)

def Flow : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] [PadicSchanuel.LocalWeights.HasFullValueGroup]
    {I J : Type} [Fintype J] {u : Ultrafilter I} {seq : I → J → ℂ_[p]}
    {D : LocalUltralimit p u} {phase : J → SpreadDescent}, Ringlet seq D phase →
    ∀ {N X : Type} (c : N → X → ℂ_[p]) (m : N → J → ℤ),
      (∀ x, D.R (lift c m D phase x) (fun i => run c m (seq i) x)) ∧
      ∀ [Finite X] [Nonempty X] {t : ℝ} (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ_[p] t) (L : Layout Plane X),
        Hit u {z | ∀ j, ‖z j‖ = 1} seq
          (fun z => P.ρ L (run c m z))
          ((D.lift.up P).ρ L (lift c m D phase))

end OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm
