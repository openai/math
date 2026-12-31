module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortInside
public import Mathlib.Data.Set.Card

/-!
# Dynamic reading stacks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite ι]

namespace Bank
variable (b : Bank R ι) (s : Set ι) (f : ι → b.Y → b.g.S)

/-- Joint row port, reading simultaneously the marked coordinates with shifts. -/
def pile : Port (b.g.Mark s) b.Label :=
  ((Port.slots (fun _ => b.g.Solo) s).trans (.right _ _)).trans
    (b.shift (fun y j => f j y)).port

lemma get_pile (x j) : (b.pile s f).get x j = x.2 j + f j x.1 := by
  rw [pile, Port.get_trans, Port.get_trans, Port.get_slots]
  rfl

lemma put_pile_fst (x y) : ((b.pile s f).put x y).1 = x.1 := rfl

lemma put_pile_in (x y) {j} (h : j ∈ s) :
    ((b.pile s f).put x y).2 j = y ⟨j,h⟩ - f j x.1 := by
  simp only [pile, Port.put_trans, Port.put_port]
  change ((Port.slots (fun _ => b.g.Solo) s).put _ y) j - f j x.1 = _
  rw [Port.put_slots_in _ h]

lemma put_pile_out (x y) {j} (h : j ∉ s) :
    ((b.pile s f).put x y).2 j = x.2 j := by
  simp only [pile, Port.put_trans, Port.put_port]
  change ((Port.slots (fun _ => b.g.Solo) s).put _ y) j - f j x.1 = _
  rw [Port.put_slots_out _ h]
  exact add_sub_cancel_right ..

end Bank

def Rig.stack (b : Rig U R ι) (s : Set ι) (u : ι → b.Sensor) (t : ℝ) : b.End :=
  fun i a => (b i).T.tag ((b i).pile s (fun j => u j i a)) t

variable {b : Rig U R ι} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Voice
variable (V : Voice b L)

/-- Pairing defect in testing a stack against cooling markers. -/
def gap (s : Set ι) (u : ι → b.Sensor) (t : Set ι) : ℝ :=
  t.ncard + (V.out (b.stack s u 1)).pair (V.out (b.stack t 0 (-1)))

/-- Single-row pairing defect. -/
def rowGap [DecidableEq ι] (j : ι) (u : b.Sensor) : ℝ :=
  1 + (V.out (b.row j u)).pair (V.out (b.axis j (-1)))

end Voice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
