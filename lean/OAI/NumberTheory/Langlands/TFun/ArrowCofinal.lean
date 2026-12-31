module

public import OAI.CategoryTheory.Langlands.TensorScaling
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Stable coverage on individual arrows
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TFun

open scoped Ac

variable {A K : Ac}
  [Tensor A] [Abel A] [Measured A]
  [Tensor K] [Abel K] [Measured K]

/-- A coefficient system inclusion with individual arrows stabilizing to
arrows from the source. Does *not* require simultaneous stabilization of
pairs. In particular the condition is useful when objects are covered after
stabilization and short exact sequences stably split. -/
structure ArrowCofinal (j : TFun A K) : Prop where
  scales : j.toAF.Scales 1
  cofinal {U V : K} (g : Mor U V) :
    ∃ b X Y : A, len A b = 1 ∧
    ∃ (f : Mor X Y) (e : IsoA (U ⊗ₒ j b) (j X)) (d : IsoA (V ⊗ₒ j b) (j Y)),
      g ▷ₐ j b ≫ₐ d.hom = e.hom ≫ₐ j.map f

theorem arrowCofinal_id (A : Ac) [Tensor A] [Abel A] [Measured A] [TensorMeasured A] :
    (TFun.id A).ArrowCofinal :=
  ⟨AF.scales_id A, fun {U V} g =>
    ⟨tUnit A, U, V, len_tUnit A, g, tRUnit U, tRUnit V, tRUnit_nat g⟩⟩

end OAI.NumberTheory.Langlands.TFun
