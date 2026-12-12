module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Defs
public import OAI.NumberTheory.Transcendence.TensorRate.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Base

/-!
## Thermal price rules, and cold costs

Spec; see Superheat and ChargeScale (including for credits).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice ExactCosts
open scoped Classical Matrix Kronecker

structure HeatLaws : Prop where
  kernel_pure {X Y Z : Type} {F : Type} [Field F] [Finite X] [Finite Y] [Finite Z] [DecidableEq Z]
      (a : Plane) (R : Layout Plane Z) (M : Matrix X Y F) :
      (((Layout.atom a X).prod R).prod ((Layout.atom a Y).prod R)).Pure
        (vec (M ⊗ₖ (1 : Matrix Z Z F)))
  direct_inf {X I : Type} {s : Finset Plane} {t : ℝ} [Finite X] [Nonempty X] [Fintype I]
      (P : Thermal t)
      (hs : s.Nonempty) {L : Layout Plane X} (hL : L.supp ⊆ s)
      {x : I → X → ℂ} (h : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition s L x) :
      OAI.NumberTheory.Transcendence.TensorRate.SoftEq (width s + t/2) (P.ρ L (∑ i, x i)) (fun i => P.ρ L (x i))
  direct_fin {X I : Type} {s : Finset Plane} {t : ℝ} {F : Type} [Field F] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F] [Finite X]
      [Nonempty X] [Fintype I] (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice F t)
      (hs : s.Nonempty) {L : Layout Plane X} (hL : L.supp ⊆ s)
      {x : I → X → F} (h : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition s L x) :
      OAI.NumberTheory.Transcendence.TensorRate.SoftEq (width s) (P.ρ L (∑ i, x i)) (fun i => P.ρ L (x i))
  move_fin (X : Type) {Z : Type} {t : ℝ} {F : Type} [Field F] [Fintype X] [Nonempty X] [Fintype Z]
      [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F] (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice F t) [Nonempty Z] (R : Layout Plane Z) (a b : Plane) (x) :
      P.ρ ((Layout.atom a X).prod R) x ≤
        2 ^ (dist a b * bits X) * P.ρ ((Layout.atom b X).prod R) x

section
variable {K : Type} [Field K]
variable {X Y : Type} {B : ConicProfile K}

variable [Fintype Y] (B) (L : Layout Plane X) (N : Layout Plane Y)

/-- Uniform cold cost bound. Also test with spectators on s
(`Set.univ` unless only working on fewer sites). -/
def ChargeScale (s : Set Plane) (M : Matrix X Y K) (b : ℝ) : Prop :=
  (∀ y, B.ρ L (M *ᵥ y) ≤ b * B.ρ N y) ∧
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z] (R : Layout Plane Z),
    R.supp ⊆ s → ∀ y,
      B.ρ (L.prod R) ((M ⊗ₖ (1 : Matrix Z Z K)) *ᵥ y) ≤ b * B.ρ (N.prod R) y

end

structure ColdActs : Prop where
  cold_res {K : Type} [Field K] {X Y : Type} (B : ConicProfile K) [Finite X] [Nonempty X] [Finite Y]
      [Nonempty Y] {L : Layout Plane X} {N : Layout Plane Y} {x y}
      (h : N.Res y L x) : B.ρ L x ≤ B.ρ N y
  cold_le_one {K : Type} [Field K] {X : Type} (B : ConicProfile K) [Finite X] [Nonempty X]
      {L : Layout Plane X} {x} (h : L.Pure x) : B.ρ L x ≤ 1
  burn_iff {K : Type} [Field K] {X Y : Type} (B : ConicProfile K) [Fintype Y] (L : Layout Plane X)
      (N : Layout Plane Y) [Nonempty Y] [Finite X] [Nonempty X] (s : Set Plane) (hN : N.supp ⊆ s)
      (M : Matrix X Y K) (b : ℝ) :
      ChargeScale B L N s M b ↔ B.ρ (L.prod N) (vec M) ≤ b
  cold_spectator {K : Type} [Field K] {X Y Z : Type} (B : ConicProfile K) [Finite X] [Nonempty X]
      [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z] [DecidableEq Z]
      (L : Layout Plane X) (N : Layout Plane Y) (R : Layout Plane Z) (M : Matrix X Y K) :
      B.ρ ((L.prod R).prod (N.prod R)) (vec (M ⊗ₖ (1 : Matrix Z Z K))) ≤
        B.ρ (L.prod N) (vec M)
  map_kron_one {K : Type} [Field K] {X Y Z : Type} {D : Type} [Field D] (σ : K →+* D)
      [DecidableEq Z] (M : Matrix X Y K) :
      (M ⊗ₖ (1 : Matrix Z Z K)).map σ = M.map σ ⊗ₖ (1 : Matrix Z Z D)
  by_adjoin {K : Type} [Field K] {X Y Z : Type} {L : Layout Plane X} {N : Layout Plane Y}
      {R : Layout Plane Z} [Fintype Z] [Nonempty Z] [Finite X] [Nonempty X] [Finite Y]
      [Nonempty Y] (B : ConicProfile K) (M : Matrix X Y K) (r : Z → K) (E : Matrix X (Z × Y) K)
      (k : (L.prod (R.prod N)).Pure (vec E))
      (eq : ∀ i j, M i j = ∑ z, r z * E i (z,j)) :
      B.ρ (L.prod N) (vec M) ≤ B.ρ R r
  pure_comp {K : Type} [Field K] {X Y Z : Type} {L : Layout Plane X} {N : Layout Plane Y}
      {R : Layout Plane Z} [Fintype Y] {M : Matrix X Y K} {P : Matrix Y Z K}
      (h : (L.prod N).Pure (vec M)) (k : (N.prod R).Pure (vec P)) :
      (L.prod R).Pure (vec (M * P))

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
