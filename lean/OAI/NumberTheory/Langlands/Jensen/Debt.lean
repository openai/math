module

public import OAI.NumberTheory.Langlands.LMS.Convolution
public import OAI.NumberTheory.Langlands.Rack.Debt
public import OAI.NumberTheory.Langlands.BLine.Fronds
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.Jensen.Relay

/-! # Jensen transport with heat debt -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Jensen

open Filter BLine Rack
open scoped Topology

universe u v w i j k

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {I J : Type*} {C : Ac} [Tensor C] [Rows C]

def DebtOn (S : LMS C) (U : Set (BLine K)) (g : Gens S K) {A : Row C}
    (x : K → S A) (a : K → ℝ) (D : ℝ) : Prop :=
  ∀ ⦃b : Box K⦄, b.set ⊆ U → ∀ T : b.Test,
    Debt T.test S (sample g b) (fun z => x z) (fun z => a z) D

/-- Local uniform oscillation bounds and classical asymptotic
equicontinuity on cofinite branches (fronds). -/
structure Spry (F : Filter J) (U : Set (BLine K)) {X : J → Type*} [∀ j, Dist (X j)]
    (x : ∀ j, K → X j) : Prop where
  bound (p) : p ∈ U → ∃ V ∈ 𝓝 p, ∃ M, ∀ᶠ j in F,
    ∀ z, pt z ∈ V → ∀ y, pt y ∈ V → dist (x j y) (x j z) ≤ M
  equi (z) : pt z ∈ U → ∀ ε : ℝ, 0 < ε → ∀ᶠ d in buds z, ∀ᶠ j in F,
    ∀ᶠ y in d.fronds, dist (x j y) (x j z) ≤ ε

structure Funded {D : J → Ac} [∀ j, Tensor (D j)] [∀ j, Rows (D j)]
    (F : Filter J) (S : ∀ j, LMS (D j)) (U : Set (BLine K))
    (g : ∀ j, Gens (S j) K)
    {A : ∀ j, Row (D j)} (x : ∀ j, K → S j (A j)) : Prop where
  spry : Spry F U x
  debt : ∃ (M : ℝ) (a : J → K → ℝ) (b : K → ℝ),
    (∀ᶠ j in F, DebtOn (S j) U (g j) (x j) (a j) M) ∧
    Spry F U a ∧ HarmOn U b ∧ (∀ z, pt z ∈ U → Tendsto (fun j => a j z) F (𝓝 (b z)))

namespace Flue

variable {D : I → Ac} [∀ i, Tensor (D i)] [∀ i, Rows (D i)]
  {F : Filter J} {σ : J → I} {S : ∀ j, LMS (D (σ j))} {T : LMS C}

structure Legal (r : Flue F σ S T) : Prop where
  tends {B A} {k : r.Link B A} {x y u v} (hx : r.Rel k x u) (hy : r.Rel k y v) :
    Tendsto (fun j => gap (x j) (y j)) F (𝓝 (gap u v))
  sh {B A} {k : r.Link B A} {x u} (hx : r.Rel k x u) (t : ℝ) :
    r.Rel k (fun j => shift (x j) t) (shift u t)
  inf {B A} {k : r.Link B A} {x y u v} (hx : r.Rel k x u) (hy : r.Rel k y v) :
    r.Rel k (fun j => x j ⊓ y j) (u ⊓ v)
  mul {B A B' A'} (k : r.Link B A) (k' : r.Link B' A') :
    ∃ l : r.Link (fun i => B i * B' i) (A * A'),
      ∀ ⦃x y u v⦄, r.Rel k x u → r.Rel k' y v →
        r.Rel l (fun j => (S j).mul (x j) (y j)) (T.mul u v)

def Finances (r : Flue F σ S T) (U : Set (BLine K)) (g : ∀ j, Gens (S j) K)
    {A : Row C} (u : K → T A) : Prop :=
  ∃ (B : _) (k : r.Link B A) (x : ∀ j, K → S j (B (σ j))),
    Funded F S U g x ∧ ∀ z, pt z ∈ U → r.Rel k (fun j => x j z) (u z)

end Flue

class DebtTransfer : Prop where
  on {K : Type k} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    [CompleteSpace K] {I : Type i} {J : Type j} {D : I → Ac.{u}} [∀ i, Tensor (D i)] [∀ i, Rows (D i)]
    {C : Ac.{v}} [Tensor C] [Rows C] {F : Filter J} [F.NeBot] {σ : J → I}
    {S : ∀ j, LMS (D (σ j))} {T : LMS C} (hc : T.Convolution)
    {r : Flue.{w} F σ S T} (hr : r.Legal)
    {U : Set (BLine K)} (hU : IsOpen U) {g : ∀ j, Gens (S j) K}
    (hg : ∀ᶠ j in F, (S j).Pure ∧ On (S j) U (g j)) {g' : Gens T K}
    (ht : ∀ ⦃A x⦄, x ∈ g' A → TameOn U x)
    (hk : ∀ ⦃A x⦄, x ∈ g' A → HarmOn U (fun z => rk (x z)))
    (h : ∀ ⦃A x⦄, x ∈ g' A → r.Finances U g x) :
    On T U g'

end OAI.NumberTheory.Langlands.Jensen
