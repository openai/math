module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.DiagramAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed.Patch

/-!
# Setting up the incidence engine

Internal conditions, abstracting away fields.

* `Weather`: the prime distribution input, on intervals.
* `Meter`: strong RR estimate usable anywhere near the scale.
* `Stage`: the setting for a propagation argument on high sides.
* `Platform`: a stage with prime distribution, and another one
  far away. There is no need to share the active places of the two.
  This is where we run the full engine.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real

variable {V A G L : Type}

namespace Route

variable [Fintype V]

open Classical in
/-- Star with log window J. When `rev` use inverse Frobenius. -/
def fan (P : Route V L) (rev : Bool) (S : Finset L) (J : Set ℝ) (g : L) : Finset V :=
  Finset.univ.filter fun v =>
    v ∈ P.active ∧ P.logP v ∈ J ∧
      (if rev then (P.frob v).symm g else P.frob v g) ∈ S

end Route

/-- Weather in log-prime windows, for label tests from a family Reg. -/
def Weather [Fintype V] (P : Route V L) (Reg : Finset L → Prop) : Prop :=
  ∀ (rev : Bool) {S} (_ : Reg S) {a b : ℝ} (_ : 0 ≤ a) (_ : a ≤ b) (_ : b ≤ 2 * P.R)
    {J : Set ℝ} (_ : Set.Ioo a b ⊆ J) (_ : J ⊆ Set.Icc a b) (g : L),
    let ρ : ℝ := S.card / (Nat.card L : ℝ)
    let F := P.fan rev S J g
    |(∑ v ∈ F, P.n v * (P.logP v * exp (-P.logP v))) - (b - a) * ρ| ≤
      P.R ^ 20 * exp (-a / 2) ∧
    |(∑ v ∈ F, P.n v * P.logP v) - (exp b - exp a) * ρ| ≤
      P.R ^ 20 * exp (b / 2)

namespace Meter

def normal (r _d w : ℝ) (I : Seg) : ℝ :=
  r ^ 25 * (max w (exp (-100 * r)))^2 * exp I.hi

def tiny (r d w : ℝ) (I : Seg) : ℝ :=
  normal r d w I * (exp (-100 * r) + I.span) + r ^ 25 * d * w

end Meter

variable [Fintype V] [Fintype A] {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (lab : G → L)

/-- The given fee suffices on all neat meshes. -/
def Meter (R : ℝ) (fee : ℝ → ℝ → ℝ → Seg → ℝ) : Prop :=
  ∀ ⦃x⦄, 0 ≤ width x → width x ≤ exp (1000 * R) →
  ∀ ⦃a⦄, 0 ≤ W.degree a → W.degree a ≤ exp (1000 * R) →
  ∀ ⦃w⦄, 0 ≤ w →
  ∀ {ι : Type} ⦃Q : Meshed L ι⦄ [Fintype ι], Q.Neat R →
  ∀ ⦃t⦄, 0 ≤ t → W.dot t ≤ exp (1000 * R) →
  ∀ s : Finset Q.Vert,
    rk (s.sup (vertex D W x a lab w Q t)) ≤
      ∑ i ∈ s, (width x * Q.cost w i + W.degree a * Q.breadth w i) +
        fee R (W.degree a) w Q.I

structure Stage (P : Route V L) (anchor : V) : Prop
    extends ranged : P.Ranged, routed : Routed W lab P where
  diagram : D.Valid W
  meter : Meter D W lab P.R Meter.normal
  spare : ∃ i, ∀ v, W.addr v ≠ some i
  span : 1 / 10 ≤ W.span
  anchor_ord : anchor ∈ W.ordinary
  anchor_excluded : anchor ∉ P.active
  anchor_min : 1 ≤ W.L anchor
  anchor_max : W.L anchor ≤ P.R

/-- Far route for low detection probes. -/
def Route.far (P : Route V L) (Z : ℝ) (active : Set V) : Route V L :=
  { P with R := Z, τ := exp (-Z / 4), active }

structure Platform (P : Route V L) (anchor : V) (Reg : Finset L → Prop) : Prop
    extends stage : Stage D W lab P anchor where
  weather : Weather P Reg
  far : ∃ Z ≥ P.R ^ 2, ∃ active, Stage D W lab (P.far Z active) anchor ∧
    Weather (P.far Z active) (fun _ => True)

/-- More permissive low sides for detection without erasure. -/
structure Scale.Soft (s : Scale) (Q : Side L) : Prop extends Q.Good where
  lo : -s.R ≤ Q.I.lo
  hi : Q.I.hi ≤ s.R
  span : exp Q.I.span ≤ s.R
  ord : Q.lowOrd s.d ≤ s.τ * s.H

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
