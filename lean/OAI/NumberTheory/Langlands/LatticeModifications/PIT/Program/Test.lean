module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arrow
public import OAI.NumberTheory.Langlands.LatticeModifications.TesterTest
public import OAI.NumberTheory.Langlands.Cube.Total

/-!
# The test of a program

Relations are exactly the totals of running tiles, including pulse cones.
(The acyclic objects in the stable tester will correspond to the thick
closure.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory DG Cube

namespace Program
variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {U : UFrame I}
    (P : Program M U D ι)

section
variable {P} {n : ℕ} {X : Board M D n}

@[instance_reducible]
def Runs.cube (c : P.Runs X) : Vtx n ⥤ P.Packet where
  obj s := ⟨_, c.ok s⟩
  map e := P.arrow _ _ (X.map (le e))
  map_id s := P.arrow_congr _ _ (c.comm.id s)
  map_comp f g := by
    refine (P.arrow_congr _ _ ((c.comm.seq (le f) (le g)).symm)).trans ?_
    symm
    exact P.arrow_comp (c.go _) (c.go _)

end

/-- Test produced by the program. -/
@[instance_reducible]
def test : Test ι where
  Packet := P.Packet
  rel Y := ∃ (n : ℕ) (X : Board M D n) (c : P.Runs X),
    P.Tile X ∧ Y = tot c.cube
  label p := P.lab p.val.tag
  rank p := PIT.rank M U p.val.box
  cone := P.cone

variable {P}

theorem Tile.rel {n : ℕ} {X : Board M D n} (h : P.Tile X) (c : P.Runs X) :
    P.test.rel (tot c.cube) :=
  ⟨_, _, c, h, rfl⟩

end Program

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
