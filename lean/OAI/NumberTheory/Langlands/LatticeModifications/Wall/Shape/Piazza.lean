module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tidy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena
public import OAI.NumberTheory.Langlands.AG.VSquare
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.AG.Grass.API

/-!
# Good spaces in the chamber
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

lemma neat [Grass.API] : S.Tidy := by
  have : ∀ i, IsScheme (ProjSpace (pt R.k) (S.auxIndex i)) := fun _ => Grass.scheme ..
  have hs : ∀ i, IsScheme (S.auxSlot i) := by
    intro i
    unfold auxSlot
    infer_instance
  constructor
  · unfold auxiliary
    infer_instance
  · unfold auxiliary
    infer_instance

attribute [local instance] Tidy.perfect
variable [S.Tidy]

instance : PerfectLocal R.p S.uArena := by unfold uArena hall; infer_instance
instance : PerfectLocal R.p S.arena := by
  have : PerfectLocal R.p (pt R.k) :=
    inferInstanceAs (PerfectLocal R.p ((pt R.k).onCore R.p))
  exact perfectLocal_pb ..

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChowModelAPI R.k] [TrimOrientLaws R]

lemma perfectQP_aux : PerfectQP S.auxiliary :=
  have := (TrimOrientLaws.aux S).rep.source
  perfectQP_via_model R.p _

lemma perfectQP_trim (m : ℕ) : PerfectQP (S.trim m) :=
  have := S.good_trim m
  perfectQP_via_model R.p _

omit [TrimOrientLaws R] in
lemma perfectQP_arena [ArenaLaws R] : PerfectQP S.arena :=
  have := S.good_arena
  perfectQP_via_model R.p _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
