module

public import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedInequality
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {X Y : Scheme.{0}} {π : X ⟶ Sp K}

def AlgPoint.image (f : Y ⟶ X) (y : AlgPoint (f ≫ π) (AlgebraicClosure K)) :
    AlgPoint π (AlgebraicClosure K) :=
  ⟨f.pt y.val, (Category.assoc _ _ _).trans y.property⟩

/-- Absolute logarithmic projective coordinate height formula. -/
def proHeight [IsProper π] {ι : Type} (s : ι → X.Raw) (x : AlgPoint π (AlgebraicClosure K)) : ℝ :=
  Height.logHeight (fun i => x.desc.eval (s i)) / Module.finrank ℚ x.field

local notation "Funcs" p : arg => (AlgPoint p (AlgebraicClosure K) → ℝ)

structure WeilFacts (π : X ⟶ Sp K) [IsProper π] : Prop where
  exists_height (L : X.Line) : ∃ h : Funcs π, IsWeilHeight L h
  iff {L : X.Line} {h : Funcs π} (hh : IsWeilHeight L h) (k : Funcs π) :
    IsWeilHeight L k ↔ ∃ C : ℝ, ∀ x, |k x - h x| ≤ C
  pull {Y : Scheme.{0}} [IsIntegral Y]
      (f : Y ⟶ X) [IsProper (f ≫ π)]
      {L : X.Line} {h : Funcs π} (hh : IsWeilHeight L h) :
    IsWeilHeight (f.lineMap L) (fun y => h (AlgPoint.image f y))
  tensor {L M : X.Line} {h k : Funcs π}
      (hh : IsWeilHeight L h) (hk : IsWeilHeight M k) :
    IsWeilHeight (L * M) (fun x => h x + k x)
  iso {L M : X.Line} {h : Funcs π} (hh : IsWeilHeight L h) (e : L.Isomorphic M) :
    IsWeilHeight M h
  generated {M : X.Line} {ι : Type} [Finite ι] (s : ι → X.Raw) (hs : M.Generates s) :
    IsWeilHeight M (proHeight s : Funcs π)
  criterion {L : X.Line} (h : Funcs π)
      {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ X) [IsProper (f ≫ π)] [Surjective f]
      {M N : Y.Line} (e : (f.lineMap L).Isomorphic (M / N))
      {ι κ : Type} [Finite ι] [Finite κ]
      {s : ι → Y.Raw} {t : κ → Y.Raw} (hs : M.Generates s) (ht : N.Generates t) :
    IsWeilHeight L h ↔ ∃ C : ℝ, ∀ y,
      |h (AlgPoint.image f y) - (proHeight s y - proHeight t y)| ≤ C
  presentation (L : X.Line) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (f : Y ⟶ X),
      IsProjective (f ≫ π) ∧ Surjective f ∧
        ∃ (M N : Y.Line), (f.lineMap L).Isomorphic (M / N) ∧
          (∃ (ι : Type) (_ : Finite ι) (s : ι → Y.Raw), M.Generates s) ∧
          (∃ (κ : Type) (_ : Finite κ) (t : κ → Y.Raw), N.Generates t)

def WeilTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π], WeilFacts π

end OAI.NumberTheory.Vojta.Geometry
