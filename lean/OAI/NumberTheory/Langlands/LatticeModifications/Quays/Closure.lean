module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Traditional
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Sampler
import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Advance
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.ChinookClosure
import OAI.NumberTheory.Langlands.AG.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.CompatibleRoot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HarborProof
import OAI.AlgebraicGeometry.Langlands.Berk.CurveClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays

open AlgebraicGeometry.Langlands

open AG Wall Sampling

variable {R : Roster} {S : Shape R} {O : Layer S}
  {D : Setting R} {r : Reading D O} {T : Trait S} {M : Model O T} {N : Precision S}
  {F : FieldOver R.toGround} {C : Scene S F}

theorem traditional_potential {ct : M.deck.Activation r C}
    {s : M.deck.special.gd.Pixel} {Z : Set (M.deck.space F.ring)} {L : EPicR s.gd}
    {d : D.Stone} {b : EReal} {u : C.Strings → EReal}
    (v : M.Valid) (l : M.Loose N) (t : Tuned ct N) (ring : Rings r L)
    (h : Traditional ct s Z L d b u) :
    Potential ct s Z L d b u := by
  have := Berk.curvesAPI
  have := Wall.harborAPI
  have := ultraChartedTheorem R.k
  have sig := signals (F := F) v.charted
  refine advance sig (facing_of sig ?_ (fun _ => Model.chinook v l t)) ring h
  obtain ⟨P,_,all⟩ := Model.modeling v l
  intro d f g eq
  exact (all ct t).1.common World.plain_valid d rfl eq

end OAI.NumberTheory.Langlands.LatticeModifications.Quays
