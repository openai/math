module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.HallKit
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Core generation -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open PIT Supply Filter

namespace Years.Age

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {p : x.Buttons}
  {d : Deck U} {s : ℕ → ℕ} {F : Face} {m : T.Records}
  (a : x.Age U p s d F m)
include a

theorem varied (w : ∀ᶠ i in U.f, (x i).Wide) :
    (x.lot U F m).Varied :=
  ⟨w,a.hedge_basic⟩

theorem fertile [ZenithLaw] [CastLaw] [CanvasLaw] (c) :
    (x.screen U F m).Fertile c :=
  let j := (ZenithLaw.polished a).toProduction
  ⟨j.valid.ready,j.valid.tiny c,j.quiet c,j.plants c⟩

end Years.Age

theorem hallLaw [ZenithLaw] [CastLaw] [CanvasLaw] [SealLaw] : HallLaw where
  dense a w c :=
    let ⟨_,b⟩ := a
    (b.fertile c).dense (b.varied w)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
