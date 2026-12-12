module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MonodromyCost

/-!
# Fees of configurations with finite monodromy

For disks in the surface interior, lifted to **any compactified finite
trivializing cover**, provided it's unramified over the disks. Disks are
coordinate disks; the lifted disks here are in the lifted coordinates.

`Ticket`: normalized fee is independent of the cover, lift/indexing,
trivialization, etc.; equivariance of solutions. For the finite-monodromy
convention of *Arithmetic estimates* §C.7 and e.g. *p-adic Schanuel* §9.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric
open scoped Topology ENNReal

universe u

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {I K : Type}

/-- All the lifts of some disks, labelled by `j : K`. -/
structure Relay {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] (c : Cap T)
    (b : T → S) (P : I → Port S) (Q : K → Port c.X) (σ : K → I) : Prop where
  legal : Legal Q
  level : ∀ j, (Q j).level = (P (σ j)).level
  disk : ∀ j, ∀ z ∈ closedBall (0 : ℂ) (Q j).radius,
    ∃ t, (Q j).tile z = c.ι t ∧ b t = (P (σ j)).tile z
  complete : ∀ i t, b t = (P i).center → ∃ j, σ j = i ∧ (Q j).center = c.ι t

variable {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U]
  {p : U → S} {X : Type u} [MetricSpace X] [WSpace X]
  {ρ : deck p →* (X ≃ᵢ X)}

def FlatOnDisks (p : U → S) (P : I → Port S) (f : U → X) : Prop :=
  ∀ i z, p z ∈ (P i).disk → ∀ᶠ w in 𝓝 z, p w ∈ (P i).disk → f w = f z

/-- Data lifted to all disks, in the chosen trivialization.

`x` picks one lift of each center to the regular cover. The coordinate `a`
is the field value in that frame. -/
structure Send (P : I → Port S) (x : I → U) (a : I → X)
    (v : GeometricSystem ρ) (Q : K → Port v.cap.X) (σ : K → I) (d : K → X) : Prop where
  away : ∀ i, Disjoint (P i).disk (branchValues v.b)
  relay : Relay v.cap v.b P Q σ
  data : ∀ j, ∃ t, (Q j).center = v.cap.ι t ∧ d j = v.frame t (x (σ j)) (a (σ j))

variable [Space X]

def fare (ρ : deck p →* (X ≃ᵢ X)) (P : I → Port S) (x : I → U) (a : I → X) : ℝ :=
  Classical.epsilon fun y =>
    ∀ (v : GeometricSystem ρ) {K : Type} [Finite K] (Q : K → Port v.cap.X) (σ : K → I) (d : K → X),
      Send P x a v Q σ d → y = fee Q d / fiberDegree v.b

structure ConfigurationCostLaw (ρ : deck p →* (X ≃ᵢ X)) (P : I → Port S) (x : I → U) (a : I → X) :
    Prop where
  good : ∃ v : GeometricSystem ρ, ∀ i, Disjoint (P i).disk (branchValues v.b)
  send (v : GeometricSystem ρ) : (∀ i, Disjoint (P i).disk (branchValues v.b)) →
    ∃ (K : Type) (_ : Finite K) (Q : K → Port v.cap.X) (σ : K → I) (d : K → X),
      Send P x a v Q σ d
  fare_eq (v : GeometricSystem ρ) {K : Type} [Finite K]
      {Q : K → Port v.cap.X} {σ : K → I} {d : K → X} :
    Send P x a v Q σ d → fare ρ P x a = fee Q d / fiberDegree v.b
  equivariant [Nonempty I] :
    ∃ f : U → X, Equivariant ρ f ∧ FlatOnDisks p P f ∧ (∀ i, f (x i) = a i) ∧
      ∀ (v : GeometricSystem ρ) {K : Type} [Finite K]
          {Q : K → Port v.cap.X} {σ : K → I} {d : K → X} {F : v.cap.X → X},
        Send P x a v Q σ d → Filled Q d F →
        ∀ t z, v.b t = p z → F (v.cap.ι t) = v.frame t z (f z)
  fare_le {f : U → X} {v : GeometricSystem ρ} {F : v.cap.X → X} :
    Equivariant ρ f → FlatOnDisks p P f → (∀ i, f (x i) = a i) →
    v.Carries f F → ENNReal.ofReal (fare ρ P x a) ≤ v.toll F
  send_roof (r : Roof p) : r.ψ.ker ≤ ρ.ker →
    ∃ (K : Type) (_ : Finite K) (Q : K → Port r.cap.X) (σ : K → I) (d : K → X),
      Relay r.cap r.b P Q σ ∧
      ∀ j, ∃ γ : deck p, (Q j).center = r.cap.ι (r.q (γ.val (x (σ j)))) ∧
        d j = ρ γ (a (σ j))
  fare_roof (r : Roof p) {K : Type} [Finite K]
      {Q : K → Port r.cap.X} {σ : K → I} {d : K → X} :
    r.ψ.ker ≤ ρ.ker → Relay r.cap r.b P Q σ →
    (∀ j, ∃ γ : deck p, (Q j).center = r.cap.ι (r.q (γ.val (x (σ j)))) ∧ d j = ρ γ (a (σ j))) →
    fare ρ P x a = fee Q d / Nat.card (deck r.b)

end

class Ticket : Prop where
  law {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U] {p : U → S}
      {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
      [DiskSpace X] [PureSpace X] [Nonempty X]
      {ρ : deck p →* (X ≃ᵢ X)}
      {I : Type} [Finite I] {P : I → Port S} {x : I → U} (a : I → X) :
    Reg p → Hol p → Nonempty (Cap S) →
    (∀ γ, WMap (ρ γ)) → (range (ρ : deck p → X ≃ᵢ X)).Finite →
    Legal P → (∀ i, p (x i) = (P i).center) → ConfigurationCostLaw ρ P x a

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
