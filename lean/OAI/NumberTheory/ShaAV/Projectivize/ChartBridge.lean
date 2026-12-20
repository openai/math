module

public import OAI.NumberTheory.ShaAV.Projectivize.Chart
public import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# Extraction of one-chart data on geometric points: interface

We will endow the geometric points with a topology, characterized by testing
opens on affine schemes. For this topology we produce one-chart data as in
`Chart`. The chart comes from an affine open of the original scheme. In
particular it transforms naturally under all field automorphisms fixing
the base field.
-/

public section
namespace SAV.Projectivize

class ChartBridge : Prop where
  exists_chart {k : Type} [Field k] [Algebra k ℂ] (A : AbVar k) :
    ∃ (_ : TopologicalSpace (A.Point ℂ)) (C : Chart (A.Point ℂ)),
      ∀ σ : ℂ ≃ₐ[k] ℂ, C.Compatible σ.toRingEquiv (A.map σ.toAlgHom)

end SAV.Projectivize
