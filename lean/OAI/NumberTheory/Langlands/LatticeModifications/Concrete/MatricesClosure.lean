module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.ChainTempo.Tempo

import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReadingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanoramaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail.Whisker
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail.Speed
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.RailProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CastClosure
import OAI.NumberTheory.Langlands.AG.Concrete.StripeClosure

/-! # Matrix localization closure -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E]

open Fix Step in
@[expose] def TorusFreeness : Prop :=
    ∀ u v : List (Step n E), ∃ g : Matches u v → Op (theater p k u v),
      (∀ i, ∃ j, (g i).HasDegree j) ∧
      Set.BijOn (fun c : Matches u v → Coord n E ℚ => ∑ i, Op.scale (charMap p k n E (c i)) (g i))
        Set.univ {x | x ∈ Op.finiteSpan _}

private theorem unwrap :
    (∃ M, MatrixSuccess p k n E M) ∧ ChainTempo p k n E ∧ TorusFreeness p k n E := by
  have := chowField k p
  have := Grass.api
  obtain ⟨K,_,⟨H⟩⟩ := Fix.exists_rail p k n E
  obtain ⟨M,t⟩ := H.exists_pulse
  refine ⟨⟨M,⟨H.matrixLaws,H.matrixFrob,⟨?_⟩,H.localization⟩⟩,H.chainTempo,H.theater_basis⟩
  exact ⟨K,_,_,_,H.formula⟩

theorem theoremLoc :
    CorrMatrixLaws p k n E ∧ CorrMatrixFrob p k n E ∧
    MatrixFormula p k n E ∧ Fix.LocalizationTheorem p k n E := by
  exact matrix_success p k n E (unwrap p k n E).1

@[scoped instance] theorem matrixLaws : CorrMatrixLaws p k n E :=
  (theoremLoc ..).1

@[scoped instance] theorem matrixFrob : CorrMatrixFrob p k n E :=
  (theoremLoc ..).2.1

@[scoped instance] theorem matrixFormula : MatrixFormula p k n E :=
  (theoremLoc ..).2.2.1

theorem localization : Fix.LocalizationTheorem p k n E :=
  (theoremLoc ..).2.2.2

@[scoped instance] theorem chainTempo : ChainTempo p k n E := by
  exact (unwrap p k n E).2.1

theorem torusFreeness : TorusFreeness p k n E := by
  exact (unwrap p k n E).2.2

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
