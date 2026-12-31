module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.AxisArc
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect

/-!
# Slope windows through a smaller setback

A native-side loupe at depths above a (possibly very early) point where
reductions are fixed, on either string. We still want Pit windows around
every clear interior point, with enough arc variation on both sides for
slope inequalities on that patch.

In terms of `Chart.arc` we drop the uniform gains on depth in returning
the arcs, also dropping label preservation. We don't need all of `Chart`
(e.g., the Window needn't be full).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Setback

open AlgebraicGeometry.Langlands

open FieldSetup Scope Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {r : S.Reading}

/-- Enough flat arc variation for a Window, on both sides with common path. -/
def Arced (W : q.Cell r 0) (hne : ∀ s, Neutral l.perm (q.profile s).word) : Prop :=
  ∀ y ∈ W.x.shell W.lo,
    ∀ {A : Type} [NormedCommRing A] [NormedAlgebra (Grain p) A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid (Grain p) A] [Nontrivial A]
      (o : A →ₐ[Grain p] Grain p) (δ : S.clock.Osc → Ban (Grain p) A),
      (∀ i, ‖δ i‖ ≤ 1) → (∀ i, Ban.eval o (δ i) = 0) →
      ∃ path : (A →ₐ[Grain p] Grain p) → q.Pair,
        (∀ x, path x ∈ W.step y (fun i ↦ Ban.eval x (δ i))) ∧
        path o = y ∧
        ∀ s, ∃ a : (q.scene s (hne s)).FlatArc A,
          ∀ x, a.strings x () = (path x).string s

/-- Windows above fixed reductions (native reading). -/
def SlopeAPI : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {c : ℝ}, q.Toll c →
    ∀ (hne : ∀ s, Neutral l.perm (q.profile s).word) {s : Bool} (X : q.Loupe (fun _ ↦ s))
      {u : S.clock.Osc → ℝ},
      (∀ y ∈ X.shell u, ∀ t, SameReduction (y.string t) (X.center.string t)) →
      ∀ z, q.shape.Clear (fun _ ↦ s) p 0 z → (∀ i, u i < z i) →
        ∃ W : q.Cell (fun _ ↦ s) 0, W.x = X ∧ z ∈ W.band ∧
          (∀ i, u i < W.lo i) ∧ Arced W hne

end OAI.NumberTheory.Langlands.LatticeModifications.Setback
