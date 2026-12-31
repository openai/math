module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Tracer
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.Patrol

/-! Label amounts and normalized plaque weights. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
open MeasureTheory

variable {R : Roster} {D : Setting R}

open Classical in
def Trace.amount (ν : D.Trace) (s : Set D.Stone) : ℝ :=
  if h : IsClopen s then ν (LocallyConstant.charFn ℝ h) else 0

lemma Trace.amount_eq (ν : D.Trace) {s : Set D.Stone} (h : IsClopen s) :
    ν.amount s = ν (LocallyConstant.charFn ℝ h) := by
  rw [amount, dite_eq_left h]

def weight (D : Setting R) (ν : D.Trace) (p : PlaqueRoot D.plaques) : ℝ :=
  ν.amount (D.plaques.extend p.S) / R.Haar.real p.K

lemma weight_eq (D : Setting R) (ν : D.Trace) (p : PlaqueRoot D.plaques) :
    D.weight ν p =
      ν (LocallyConstant.charFn ℝ (D.plaques.clopen_extend p.large)) / R.Haar.real p.K := by
  rw [weight, ν.amount_eq (D.plaques.clopen_extend p.large)]

lemma Balanced.amount_nonneg {ν : D.Trace} (h : D.Balanced ν) (s) : 0 ≤ ν.amount s := by
  unfold Trace.amount
  split
  · apply h.nonneg
    rw [LocallyConstant.coe_charFn]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one)
  · exact le_rfl

lemma Balanced.weight_nonneg {ν : D.Trace} (h : D.Balanced ν) (p) : 0 ≤ D.weight ν p :=
  div_nonneg (h.amount_nonneg _) ENNReal.toReal_nonneg

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
