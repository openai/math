module

public import OAI.NumberTheory.Langlands.LatticeModifications.Universal
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.LatticeModifications.Pullback
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.AG.SheafBasic

/-! # Atlas and its specialization to the standard lattice -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} (σ : E ≃ E) (w : List (Step n E)) (l : ℕ∞)

namespace uAtlas

variable (p k)

abbrev foot : uAtlas p k σ w l ⟶ latSpace p k n E := returnLeg.base ..

abbrev std : Space k := pb (foot p k σ w l) (latSpace.stdHom ..)

end uAtlas

namespace returnLeg

open Langlands

variable {T : Space k} (i o : T ⟶ latSpace p k n E)

instance [Zariski T] : Zariski (returnLeg w l i o) :=
  .of_isPullback (isPullback_drop ..)

instance [Finite E] [PerfectLocal p T] : PerfectLocal p (returnLeg w l i o) :=
  (isPullback_drop ..).perfectLocal ..

instance [Finite E] [PerfectLocal p T] [Zariski T] : IsPerfect p (returnLeg w l i o) :=
  PerfectLocal.isPerfect p

end returnLeg
end OAI.NumberTheory.Langlands.LatticeModifications
