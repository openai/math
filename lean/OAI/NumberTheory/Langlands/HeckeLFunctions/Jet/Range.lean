module

public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.FilmFilm
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Spanning conditions across axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope
variable {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith}
  {X Y H : C} {m : ℝ} {P : S.Paint R} {P' : S'.Paint R'}

def Calm (P' : S'.Paint R') (j : S.Shift S') : Prop :=
  ∀ {X} (p : S.Cut X), (P'.bundle X).Clear (P'.chip (j.cut p))

structure OpenShutter (P : S.Paint R) : Prop where
  dense : R.IsDense
  complete : S.sys.Complete
  whole : P.emb.Surjective

variable {R₂ : Arith} {P₂ : S'.Paint R₂}

structure Orbit.Range (x : Port P P') (y : Port P P₂) : Prop where
  west : Calm P₂ x.j
  east : Calm P' y.j
  span : ∃ (ι : Type) (z : ι → S.Shift S'),
    (⨆ i, (z i).e.range).attain = ⊤ ∧
    ∀ i, z i = x.j ∨ z i = y.j ∨ Calm P' (z i) ∧ Calm P₂ (z i)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
