module
public import OAI.NumberTheory.ShaAV.Torus.API
public import OAI.NumberTheory.ShaAV.Metric.Size

/-!
# Archimedean uniformization interface
-/

public section
noncomputable section

namespace SAV
open OAI.NumberTheory.ShaFiniteness

/-- Torus coordinates, uniformly comparable with chordal distance. -/
class ArchTorusKit : Prop where
  torus (X : AV) [X.Algebraic] :
    ∃ C > (0 : ℝ), ∀ e : AutC, ∃ t : X ≃+ Torus X.g, ∀ x y : X,
      dist (t x) (t y) ≤ C * X.chord (.inf e) x y ∧
      X.chord (.inf e) x y ≤ C * dist (t x) (t y)

namespace AV

variable [hT : ArchTorusKit] (X : AV) [X.Algebraic]
include hT

def torConst : ℝ := (hT.torus X).choose

theorem torConst_pos : 0 < X.torConst := (hT.torus X).choose_spec.1

def torus (e : AutC) : X ≃+ Torus X.g := ((hT.torus X).choose_spec.2 e).choose

theorem torus_dist_le (e : AutC) (x y : X) :
    dist (X.torus e x) (X.torus e y) ≤ X.torConst * X.chord (.inf e) x y :=
  (((hT.torus X).choose_spec.2 e).choose_spec x y).1

theorem chord_le_torus (e : AutC) (x y : X) :
    X.chord (.inf e) x y ≤ X.torConst * dist (X.torus e x) (X.torus e y) :=
  (((hT.torus X).choose_spec.2 e).choose_spec x y).2

end AV
end SAV
