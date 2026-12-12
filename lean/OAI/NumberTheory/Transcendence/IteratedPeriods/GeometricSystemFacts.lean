module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricSystems
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate

import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-! # Field of definition and mixed Hodge structures of geometric systems -/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry Groups MumfordTate

/-- Base-field realization, mixed Hodge structures, and Tate objects for geometric systems. -/
class GeometricSystemFacts : Prop where
  over_base {K} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K HT n}
      (h : CellGenerated K X) :
    ∃ (Z : Cell (SchFT K)) (i : ℤ) (r : Z.Frames (algebraMap K ℂ) i n), X = r.arch K
  isMHS {K} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K HT n}
      (hx : GeometricSystem K X) :
    X.IsMHS id
  eq_arch {K} (h : K ≤ qbar) : GeometricSystem K = ArchGeometric K
  tate (K) : GeometricSystem K (archTate K)

namespace CellGenerated
export GeometricSystemFacts (over_base)
end CellGenerated

namespace GeometricSystem
export GeometricSystemFacts (isMHS eq_arch tate)
end GeometricSystem

theorem GeometricSystemFacts.of_archTateTheory [ArchTateTheory] : GeometricSystemFacts where
  over_base {K} {_} _ _ {_} h := by
    obtain @⟨_, _, _, _, _, _, Z, _, r, hs⟩ := h
    exact ⟨_, _, _, ((archRule_natural K).obj_along
      (Z.isCart_bc _) hs.comp_lift .val r).symm⟩
  isMHS {K} {_} _ _ {_} hx := by
    refine RSys.Pred.generate_le ?_ (RSys.tensorClosed_isMHS K id) _ _ _ _ hx
    rintro _ _ _ _ ⟨r, hs⟩
    exact (r.arch_hasMHS hs).isMHS
  eq_arch {K} h := by
    refine le_antisymm (RSys.Pred.generate_le ?_ (archRule K).closed)
      (GeometricSystem.arch_le K)
    rintro _ _ _ _ ⟨r, hs⟩
    exact r.arch_geometric h hs
  tate K := GeometricSystem.of_arch (geometric_archTate K)

theorem GeometricSystemFacts.holds : GeometricSystemFacts :=
  @GeometricSystemFacts.of_archTateTheory ArchTateTheory.assembled

end OAI.NumberTheory.Transcendence.IteratedPeriods
