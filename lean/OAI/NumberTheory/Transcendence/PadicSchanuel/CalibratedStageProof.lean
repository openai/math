module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibratedStage
public import OAI.NumberTheory.Transcendence.Schanuel.GridData.Basic
import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Bounds
import Mathlib.Analysis.Real.Cardinality

/-!
# Constructing a calibrated measurement stage

The active-filtration theorem and the measurement theorem of complex Schanuel produce the required measurements.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing MovingFlags Filter

public theorem CalibratedStageExistence.of_filtration
    [TransmissionLaw] (grid : GridData.FiltrationExists) [MeasurementExistence] : CalibratedStageExistence := by
  intro _ p _ j r h N R₀
  obtain ⟨f, E, kit, admissiblePair⟩ := h
  let : ∀ i v, (E i v).Kit := fun i v => (kit i v).some
  choose B A tr using fun i => TransmissionLaw.exists_tr (E i ()) (j.plan.pattern (f.n i))
  let M := Specialization.mantle f (fun i _ => A i) ()
  let β := 1 - j.d.a / 16
  have bpos : 0 < β := by unfold β; linarith only [j.d.a_lt]
  have bhi : β < 1 := by unfold β; linarith only [j.d.a_pos]
  have sig : Nonempty (ActiveFiltration M β j.d.clock.activity) := by
    have act : j.d.clock.activity = (1 - β) / 3 := by
      change j.d.a / 48 = _
      unfold β
      ring
    rw [act]
    refine grid M (Specialization.mantle_shallow ..) ?_ β bpos bhi
    exact fun i => ⟨⟨ℕ, j.plan.sky _, rfl, E i (), inferInstance,
      j.plan.pattern _, rfl, B i, (tr i).some⟩⟩
  obtain ⟨bad, count, fire⟩ := MeasurementExistence.measure sig.some bhi N
  have fresh : ¬ Set.Ioo (1 - j.d.a / 4) (1 - j.d.a / 8) ⊆ bad := by
    intro sub
    have := Cardinal.Real.Ioo_countable_iff.mp (count.mono sub)
    linarith only [this, j.d.a_pos]
  obtain ⟨x, ⟨lo, hi⟩, hx⟩ := Set.not_subset.mp fresh
  have xpos : 0 < x := by linarith only [lo, j.d.a_lt]
  have xhi : x < β := by unfold β; linarith only [hi, j.d.a_pos]
  obtain ⟨R, big, ⟨m⟩⟩ := ((eventually_ge_atTop (max R₀ (2 * N + 1))).and
    (fire x xpos xhi hx)).exists
  -- Choose admissible pairs for the selected waist.
  let s : MeasurementStage j := ⟨f, A, x, ⟨lo.le, hi.le⟩, N, R, max_le_iff.mp big |>.2, m⟩
  obtain ⟨H, hH⟩ := admissiblePair s.w
  exact ⟨s, ⟨E, B, fun i => (tr i).some, H⟩, rfl, max_le_iff.mp big |>.1, hH⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel
