module

public import OAI.NumberTheory.Transcendence.MixedTate.Jac.Conditions
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XAnalyticLog

/-!
# Jac realization with logarithmic input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open AlgebraicGeometry CategoryTheory Cell Analytic

def LogInput {U D X : SchFT qbar} {d : D ⟶ U}
    (P : Submodule ℂ ((pair d).HB qfiber ℂ 1)) (j : U ⟶ X) : Prop :=
  ∃ hd, ∀ c ∈ P, pairB qfiber ℂ 1 d c ∈ logPeriods (j.an qfiber) (d.an qfiber) hd

class Realization : Prop where
  compact {U D : SchFT qbar} {d : D ⟶ U} [Nonempty (D.pt qfiber)]
    {G : AGp (Sp ℂ)} {g : H1 d qfiber →ₗ[ℚ] G.Lie cfiber} {P}
    (hu : IsCompactCurve U) (hG : G.AbVar)
    (hr : LinearMap.range g ≤ G.latticeQ cfiber)
    (hg : HodgeCondition P g)
    (hl : LogInput P (𝟙 U)) : IsRealized g
  semi {U D X : SchFT qbar} {d : D ⟶ U} {j : U ⟶ X} [Nonempty (D.pt qfiber)]
    {J : Type} [Finite J] {b : J → (SFT.base (Sp qbar) ⟶ X)}
    {G : AGp (Sp ℂ)} {s : G.SemiData} {g : H1 d qfiber →ₗ[ℚ] G.Lie cfiber} {P}
    (hu : IsCurveCap b j)
    (hr : LinearMap.range g ≤ G.latticeQ cfiber)
    (hg : HodgeCondition P g) (hw : WeightCondition s j g)
    (hl : LogInput P j) : IsRealized g

end OAI.NumberTheory.Transcendence.MixedTate.Jac
