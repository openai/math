module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.SimplexOracle
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.SimplexPeriod
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Display
public import OAI.NumberTheory.Transcendence.MumfordTate.A.QEPI

/-!
# Reduction of regular-simplex relations to geometric ones
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology


open Effective Cell AlgebraicGeometry

abbrev ratPlace := Sp.pt (algebraMap ℚ ℂ)

@[implicit_reducible]
def ratRepHB (A : Cell (SchFT ℚ)) [CellRep A] : ERep (A.HB ratPlace ℚ 0) :=
  inferInstance

attribute [local instance] ratRepHB

class SimplexData : Prop where
  data : Can (INPUT n, INPUT l : Leaf n, ALL h : l.Good,
    cellData l.p.diagram.cell ∧ₑ getE (l.p.fClass l.row) ∧ₑ getE (h.periodFunctional ratPlace ℚ))

variable [HBFinite] [SimplexPeriod] [SimplexData] [QEPI]

lemma oracle_pieces :
    Can (ALL (ι : Type) [Fintype ι] [ERep ι], finData ι ⟶ₑ INPUT p : ι → Piece,
      PIOracle (fun i => (p i).value)) := by
  eff_intro' ι p
  have eq (i) := (p i).2.property.periodPair (algebraMap ℚ ℂ)
  simp only [Piece.value, ← eq]
  eff_apply QEPI.oracle
  · eff
  · eff_intro i
    eff_apply SimplexData.data _ _ (p i).2.property eff_fst <;> eff
  · eff
  · eff_intro i
    eff_apply SimplexData.data _ _ (p i).2.property eff_snd eff_fst <;> eff
  · eff_intro i
    eff_apply SimplexData.data _ _ (p i).2.property eff_snd eff_snd <;> eff

theorem assemblyStepSimplexOracle : SimplexOracle where
  oracle := by
    eff_intro' ι x +_ +hx
    eff_obtain p hp := can_choose_find ι (fun _ => Piece) (fun i a => a.value = x i)
    · eff
    · eff_apply hx
    rw [← show (fun i => (p i).value) = x from funext hp]
    eff_apply oracle_pieces <;> eff

end OAI.NumberTheory.Transcendence.Rect
