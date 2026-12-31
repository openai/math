module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Lamp
public import OAI.NumberTheory.Langlands.Reel.Surface

/-!
# Energy bound from a single-script saturated assay
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open Analysis.Langlands

open BlochKato Assay Lab EN _root_.MeasureTheory Filter TimeGroup
open scoped Topology RealInnerProductSpace


class Ventilation : Prop where
  bound
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {R : Roll K} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {I : Type} {n : I → ℕ} {A : I → Lab finiteKit}
    {E : ∀ i, Engine (C.surface R (n i))}
    {L : ∀ i, Lamp (E i) (A i) V}
    {S : Scene} {U : UFrame I}
    (h : Shaped U L S)
    {α : Type} [Fintype α] (b : OrthonormalBasis α ℝ V)
    (f : α → Age C.base.G)
    (hf : ∀ i j z, C.pull (n i) (f j) z = ⟪b j, (L i).glow z⟫)
    (hH : ∀ j, Age.H (f j) = 0) (hV : ∀ j, Age.V (f j) = 0)
    {cap : ℝ} (hp : ∀ᶠ i in U.f, -cap ≤ (L i).pay) :
    ∑ j, (C.baseScore R).Q (f j) ≤ cap

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
