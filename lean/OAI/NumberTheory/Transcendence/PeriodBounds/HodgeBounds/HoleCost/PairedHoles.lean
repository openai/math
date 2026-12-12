module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.AffineHoles
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.ConfigurationCost

/-!
# Pair-of-holes convention

For *Arithmetic estimates* H.9 and *p-adic Schanuel* Lemma 9.5, to interpret `Roof.tab`, here is its
relation to the general conventions of Ticket.

`Moor.pair`: the two holes in the base. `Mooring`: equalities for
their centers, shape etc.; the pair on any Roof is a `Relay`, and so
(for a Roof killing monodromy) we identify `tab` with
`fare`, i.e., the cost with degree normalization. See also `Ticket`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Metric

universe u

variable {U : Opens ℂ}

namespace Moor

def ends {X : Sort*} (x y : X) (i : Bool) : X :=
  cond i y x

def side {D : Type} : D ⊕ D → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

/-- The affine holes (false for first, true for second). -/
def pair (x y : U) (l : ℝ) (i : Bool) : SurfaceEnergy.Port U :=
  letI : Nonempty U := ⟨x⟩
  ⟨(openTile U).affine 1 (ends x y i : U) one_ne_zero, l⟩

structure Shape (x y : U) (l : ℝ) : Prop where
  legal : Legal (pair x y l)
  level (i) : (pair x y l i).level = l
  center (i) : (pair x y l i).center = ends x y i
  tile (i) {z} : z ∈ (pair x y l i).tile.source →
    ((pair x y l i).tile z : ℂ) = ((ends x y i : U) : ℂ) + z

end Moor

open Moor

class Mooring : Prop where
  shape {U : Opens ℂ} {x y : U} {l : ℝ} : Twins U x y l → Shape x y l
  relay {U : Opens ℂ} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {p : T → U}
      (r : Roof p) {x y : r.T} {l : ℝ} :
    Twins U (r.b x) (r.b y) l →
      Relay r.cap r.b (pair (r.b x) (r.b y) l) (r.duo x y l) side
  fare_eq {U : Opens ℂ} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {p : T → U}
      (r : Roof p) {x y : T} {l : ℝ} (h : Twins U (p x) (p y) l)
      {X : Type u} [MetricSpace X] [Space X] [WSpace X]
      {ρ : deck p →* (X ≃ᵢ X)} (ker : r.ψ.ker ≤ ρ.ker)
      {a b : X} (law : ConfigurationCostLaw ρ (pair (p x) (p y) l) (ends x y) (ends a b))
      {s t : deck r.b → X}
      (hs : ∀ γ, s (r.ψ γ) = ρ γ a) (ht : ∀ γ, t (r.ψ γ) = ρ γ b) :
    fare ρ (pair (p x) (p y) l) (ends x y) (ends a b) = r.tab (r.q x) (r.q y) l s t

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
