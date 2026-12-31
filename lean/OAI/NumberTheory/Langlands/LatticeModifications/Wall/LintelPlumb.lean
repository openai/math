module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Unmoving combs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Comb
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {l : ℕ} (x : S.atlas l (baseAlg R.k))

def pin : R.line ⟶ S.atlas l where
  app {_} _ := (S.atlas l).map (fromBase _) x
  naturality _ _ := by rw [← Space.map_comp,fromBase_comp]

/-- Fixed-center coordinates. -/
def plumb : Comb x :=
  byTime x (𝟙 _) (0 : R.Coord _) (pin x)

lemma plumb_sound (P) : (plumb x).Sound P := by
  apply sound_byTime
  · exact OpenImm.of_isIso _
  · rfl
  · exact Eq.trans (congrArg (fun f => (S.atlas _).map f x) fromBase_baseAlg)
      ((S.atlas _).map_id _)

lemma plumb_inc : (plumb x).inc = 𝟙 _ := rfl

variable [NeZero l]

lemma plumb_full : (plumb x).full = prod.snd .. ≫ Shape.reeds x := rfl

lemma plumb_z : (plumb x).z = prod.snd .. ≫ Shape.rung x := by rw [z,plumb_full]; rfl
lemma plumb_W : (plumb x).W = prod.snd .. ≫ Shape.wing x := by rw [W,plumb_full]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Comb

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory
variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

class PlumbLaw (S : Shape R) : Prop where
  oriented {l : ℕ} [NeZero l] (x : S.atlas l (baseAlg R.k)) : (Comb.plumb x).Oriented

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
