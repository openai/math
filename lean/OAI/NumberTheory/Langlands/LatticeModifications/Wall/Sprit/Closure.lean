module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit.Rigging
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CrossStaff.Traverse
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit.Sail
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.Cup.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PierClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.HarborClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborClosure

/-!
# Sprit glossary closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit

open AG GD Filter
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster}

theorem traverse (S : Shape R) (l : ℕ) [NeZero l] :
    CrossStaff.Traverse S l :=
  CrossStaff.traverse

theorem bare_volume (S : Shape R) (rk : S.RankOne) :
    Bare S := by
  have pier : PierAPI R := inferInstance
  have hull : S.BareAPI := inferInstance
  refine ⟨PierAPI.bare_valid (self := pier), ?_⟩
  filter_upwards [Shape.arborLaw S, eventually_ge_atTop (1 + S.buffer)] with l t h
  have hl : S.Fits 1 l := ⟨zero_lt_one, by unfold Shape.throttle; exact_mod_cast h⟩
  have : NeZero l := ⟨by omega⟩
  refine ⟨hl.le, Payload.bare.valid_here .., t.tiled, Shape.Veranda.tileBase l, fun w => ?_⟩
  rw [← Shape.BareAPI.cup (self := hull) hl rk t.tiled]
  congr 1
  exact (linePull_refl _).symm

theorem log_api (R : Roster) : LogAPI R where
  voyage S := voyage ((Shape.arborLaw S).mono fun _ h => h.tiled)

theorem forecast {B : Ground} {Leg : Type} [Fintype Leg] (a : Scanner B Leg)
    (hp : ∀ i, 0 < a.clock.dim i) : a.Flight := by
  have := log_api (roster B)
  exact a.flight hp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit

