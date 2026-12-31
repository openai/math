module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.BinaryDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Geometry

/-!
# Laws for denominators

Closure/bounds needed to select operators. They intentionally don't
encode that a denominator comes from a tape. These laws are *not*
claimed sufficient for the horizon theorem, which must use the concrete
denominators.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}

/-- Closure and bounds for denominators. -/
class Laws (D : W.Denoms) : Prop where
  cutoff {X Y : W.C} {U} {d : G.Z → G.Z → Mor X Y} :
    D.Has U d → U.IsCutoff
  factor {X Y : W.C} {U} {d : G.Z → G.Z → Mor X Y} :
    D.Has U d →
      ∃ (T : W.C) (a : Mor X T) (b : Mor T Y), W.Strict a ∧ W.Strict b ∧
        ((∀ x y, d x y = W.tr y a ≫ₐ W.tr x b) ∨
         (∀ x y, d x y = W.tr x a ≫ₐ W.tr y b))
  pole {X Y : W.C} {U} {d : G.Z → G.Z → Mor X Y} :
    D.Has U d → ∀ x y, U (x / y) = 0 →
      ∃ e : IsoA X Y, e.hom = d x y ∧ W.score.Pole U x y e.inv
  shift {X Y : W.C} {U} {d : G.Z → G.Z → Mor X Y} :
    D.Has U d → ∀ u v, D.Has (U.shift u v) (fun x y => d (u * x) (v * y))
  flip {X Y : W.C} {U} {d : G.Z → G.Z → Mor X Y} :
    D.Has U d → D.Has U.flip (fun x y => d y x)
  amp {X Y : W.C} {U} {d : G.Z → G.Z → Mor X Y} :
    D.Has U d → ∀ V, 0 < W.size V → D.Has U (fun x y => d x y ▷ₐ V)
  iso {X Y X' Y' : W.C} {U} {d : G.Z → G.Z → Mor X Y} :
    D.Has U d → ∀ (a : IsoA X' X) (b : IsoA Y Y'), W.Clear a.hom → W.Clear b.hom →
      D.Has U (fun x y => a.hom ≫ₐ d x y ≫ₐ b.hom)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
