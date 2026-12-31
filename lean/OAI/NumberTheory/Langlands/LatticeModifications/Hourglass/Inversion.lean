module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Tick
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks

/-!
# Hourglass: inverting at cube tests

Equal exactness tests in two contexts under the tick hypotheses.
The rightmost consequence has no extra hypothesis on the cube: the
comparison is layerwise and also compares ranks of composites.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply PIT

class Inversion : Prop where
  test [Serre.Available.{0}] {I : Type} {M : Machine I}
    (U : UFrame I) (v : Viewer M) {n : ℕ} (z : Bool → Sheet M.N Idle) (X : Board M Idle n) :
    Winds U v (fun i => (X.obj i).box) (fun b => (z b).box) →
    (∀ b i, (U.ranked _).ok (v.obj (z b * X.obj i).box)) ∧
    ((v.reader U).Exact (X.wl (z true)) ↔ (v.reader U).Exact (X.wl (z false)))
