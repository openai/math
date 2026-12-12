module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter

/-!
# Upper-cap projection and its Reynolds description

API for the last paragraph of *Arithmetic estimates* §D4.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

section
variable [Digit]

/-- Metric projection to the upper cap. -/
def reynolds {A : Arena} {X : Type} [AddCommGroup X] (u : ℝ) (x : A X) : A X :=
  project {z | Upper u z} x

open scoped Alphabet in
/-- Pool average: one spectator alphabet (can be a large product),
placed first. -/
def pool {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X]
    (u : ℝ) (x : A X) (Y : Type) [Alphabet Y] : A (Y × X) :=
  SurfaceEnergy.av (fun f : Y → X => run (shear f) (A.anchor Y u ⊠ x))

class ReynoldsLaw (A : Arena) : Prop where
  upper_reynolds {X : Type} [AddCommGroup X] (u : ℝ) (x : A X) :
    Upper u (reynolds u x)
  dist_reynolds {X : Type} [AddCommGroup X] (u : ℝ) (x y : A X) :
    dist (reynolds u x) (reynolds u y) ≤ dist x y
  reynolds_proj {X : Type} [AddCommGroup X] {u : ℝ} (x : A X) {y : A X}
      (h : Upper u y) :
    dist x (reynolds u x) ≤ dist x y
  lower_reynolds {X : Type} [AddCommGroup X] {l u : ℝ} {x : A X}
      (h : Lower l x) (e : l ≤ u) :
    Lower l (reynolds u x)
  length_reynolds {X : Type} [AddCommGroup X] (u : ℝ) (x : A X) :
    A.length (reynolds u x) ≤ A.length x
  reynolds_pack {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
      (u : ℝ) (x : A X) (y : A Y) :
    reynolds u (x ⊠ y) = reynolds u x ⊠ reynolds u y
  /-- Uniformly over sufficiently large pools. -/
  approx_pool {X : Type} [AddCommGroup X] [Alphabet X]
      (u : ℝ) (x : A X) {ε : ℝ} (h : 0 < ε) :
    ∃ N, ∀ (Y : Type) [Alphabet Y], N ≤ Nat.card Y →
      dist (pool u x Y) (A.anchor Y u ⊠ reynolds u x) < ε

export ReynoldsLaw (upper_reynolds dist_reynolds reynolds_proj lower_reynolds
  length_reynolds reynolds_pack approx_pool)
end

/-- Reynolds theorem bundle. Assembly node. -/
class ReynoldsFact : Prop where
  law [Digit] {A : Arena} [Saturated A.S] : ReynoldsLaw A

attribute [instance] ReynoldsFact.law

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena
