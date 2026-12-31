module

public import OAI.NumberTheory.Langlands.FRep.Cut
public import OAI.NumberTheory.Langlands.FRep.Geometric

/-!
# Mixed weight theory interface

The principle that geometric coefficients have weight filtrations and
their pure pieces are semisimple. `pure` is sw:zero. We state the weight
cut and graded-property versions together for convenience.

This interface is independent of the analytic order results.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

namespace FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  [PeriodRings] (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ)

structure MixedAt : Prop extends X.HasWeightFiltration ι where
  geometric_gr (j) : (X.weightGr ι j).Geometric
  weight_gr (j) : (X.weightGr ι j).HasWeight ι j
  pure {j} (hw : X.HasWeight ι j) : X.Semisimple

end FRep

class WeightFiltrationTheory [PeriodRings] : Prop where
  mixed
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    (ι : QpBar p ≃+* ℂ) : X.MixedAt ι

namespace FRep.Geometric

variable [PeriodRings] [WeightFiltrationTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}

export WeightFiltrationTheory (mixed)

theorem pure_semisimple (hX : X.Geometric) {w} (hw : X.HasWeight ι w) :
    X.Semisimple :=
  (hX.mixed ι).pure hw

end FRep.Geometric
end OAI.NumberTheory.Langlands
