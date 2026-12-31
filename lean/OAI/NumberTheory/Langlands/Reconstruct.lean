module

public import OAI.NumberTheory.Langlands.CommonDefs
public import OAI.NumberTheory.Langlands.WDPurity
public import OAI.NumberTheory.Langlands.WD.Sub
public import OAI.NumberTheory.Langlands.TraceSpectra
public import Mathlib.GroupTheory.Index

/-!
# Reconstruction of pure pairs (API)

Paper 7. Jordan data on coinvariants, even just in a bounded
range of positive degree, suffice to recover the actual pair.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open WeilDegree

/-- Index of the kernel in the inertia subgroup. -/
noncomputable def FRep.inertiaIndex {k W : Type} [Field k]
    [Group W] [TopologicalSpace W] [WeilDegree W] (X : FRep k W) : ℕ :=
  (X.ρ.comp (inertia W).subtype).ker.index

namespace WeightMonodromy

/-- Reconstruction of pure pairs. -/
class Reconstruction : Prop where
  algebraic {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
      {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      {X : WD k W} {w : ℝ} :
    X.Pure w → ∀ ι : AlgClosure ℚ →+* k, ∃ M : WD (AlgClosure ℚ) W, (M.map ι).Iso X
  bounded {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
      {k l : Type} [Field k] [CharZero k] [IsAlgClosed k]
      [Field l] [CharZero l] [IsAlgClosed l]
      {ι : AlgClosure ℚ →+* k} {ι' : AlgClosure ℚ →+* l}
      {X : WD k W} {Y : WD l W} {w : ℝ} {n : ℕ} :
    X.Pure w → Y.Pure w →
    (∀ j, (X.top j).dim ≤ n) → (∀ j, (Y.top j).dim ≤ n) →
    (SameWD ι ι' X Y ↔
      ∀ g : W, 0 < deg g → deg g ≤ n → SameJordan ι ι' (X.coinv.ρ g) (Y.coinv.ρ g))
  compare {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
      {k l : Type} [Field k] [CharZero k] [IsAlgClosed k]
      [Field l] [CharZero l] [IsAlgClosed l]
      {ι : AlgClosure ℚ →+* k} {ι' : AlgClosure ℚ →+* l}
      {X : WD k W} {Y : WD l W} {w : ℝ} :
    X.Pure w → Y.Pure w →
    (∀ g : W, 0 < deg g → SameJordan ι ι' (X.coinv.ρ g) (Y.coinv.ρ g)) →
    SameWD ι ι' X Y

/-- Uniform passage from rationality to definition for pure pairs. -/
class BoundedInertiaDescent : Prop where
  extension (E : IntermediateField ℚ (AlgClosure ℚ)) [FiniteDimensional ℚ E] (n : ℕ) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), E ≤ D ∧ FiniteDimensional ℚ D ∧
      ∀ {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
        {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
        {ι : AlgClosure ℚ →+* k} {X : WD k W} {w : ℝ},
        X.Pure w → X.r.inertiaIndex ≤ n → RationalWD ι E X → DefinedWD ι D X

end WeightMonodromy
end OAI.NumberTheory.Langlands
