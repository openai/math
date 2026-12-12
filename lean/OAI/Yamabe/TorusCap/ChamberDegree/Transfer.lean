module

public import OAI.Yamabe.TorusCap.ChamberDegree.SignedExterior
public import OAI.Yamabe.TorusCap.Chambers.Labels
import OAI.Yamabe.TorusCap.Chambers.Chamber
import OAI.Yamabe.TorusCap.Chambers.LabelFacts
import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorIdentities
import OAI.Yamabe.TorusCap.ChamberDegree.WallBridge
import OAI.Yamabe.TorusCap.ChamberDegree.Constancy
import OAI.Yamabe.TorusCap.Chambers.Transfer

/-!
The active labels for the calibration slope and the new slope have equal absolute
exterior degree. The chamber coefficient transports the signed degree to the other
labels.
-/

namespace OAI

public section

namespace Yamabe.TorusCap.ChamberDegree.ExteriorData

open Yamabe.TorusCap.Chambers Yamabe.Monopole

variable (D : ExteriorData) (hD : D.DegreeHypotheses)
include hD

/-- The absolute degree (option-valued) survives calibration-label transfer. -/
theorem active (k : ℕ) :
    D.weakDegree (activeNew k) = D.weakDegree active₂ := by
  -- One chamber is incident to both labels, and Euler multipliers are 1 there.
  obtain ⟨c, ho, hn⟩ := active_transfer k
  have h := (hD.flagDegree_const c hn ho).1
  rw [(D.nonres_transfer hD _ _ ho (res_labels₂ active₂_mem)).1,
      (D.nonres_transfer hD _ _ hn (res_labelsNew (activeNew_mem k))).1,
      roots_active₂, roots_activeNew k] at h
  simpa only [Finset.card_empty, pow_zero, one_mul, Option.map_id'] using h

variable (j : D.i.ComplexData gaugeTraceStructure traceStructure)

private theorem natAbs_label {t : TorusAngles} (ht : t ∈ labels₂) :
    (D.signedWeakDegree j t).natAbs = (D.weakDegree t).getD 0 :=
  Degree.complexDegree_natAbs
    (hD.isolatedLocus_weakSol (labels₂_subset ht).1 (res_labels₂ ht)) (hD.symbol_weak j t)

theorem natAbs_active :
    (D.signedWeakDegree j active₂).natAbs = (D.weakDegree active₂).getD 0 :=
  D.natAbs_label hD j active₂_mem

/-- Assuming no contribution from the old inactive labels (absolute count
zero or undefined), transport from old active label to all new labels with
explicit integer factors. -/
theorem signedDegree_transport (k : ℕ)
    (h : ∀ t ∈ labels₂, t ≠ active₂ → (D.weakDegree t).getD 0 = 0) :
    ∀ t ∈ labelsNew k, D.signedWeakDegree j t = (degreeCoefficient t : ℤ) * D.signedWeakDegree j active₂ := by
  -- Pick signed chamber degrees. Constancy means we can apply the wall and
  -- Euler laws to these. Therefore it's just the arithmetic transport theorem.
  let d := fun c : Chamber => D.signedFlagDegree j c c.nonempty_cell.some
  have atCell (c : Chamber) {t} (ht : t ∈ c.cell) : d c = D.signedFlagDegree j c t :=
    (hD.flagDegree_const c c.nonempty_cell.some_mem ht).2 j
  apply Chambers.transport k d (D.signedWeakDegree j)
  · intro w
    rw [show (fun i => d (w.sector i)) = _ from funext fun i => atCell _ (w.incident i)]
    exact D.wall_law hD j w
  · exact fun c t ht hr => (atCell c ht).trans ((D.nonres_transfer hD t c ht hr).2 j)
  · intro t ht
    have ht₂ : t ∈ labels₂ := Or.inr ht
    rw [← Int.natAbs_eq_zero, D.natAbs_label hD j ht₂]
    apply h t ht₂
    rintro rfl
    obtain ⟨i, hi⟩ := ht.2.1
    exact hi (active₂_simple i)

end Yamabe.TorusCap.ChamberDegree.ExteriorData

end

end OAI
