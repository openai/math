module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Bounds
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Filtration
import Mathlib.Analysis.Real.Cardinality

/-!
# Simultaneous choice of exponent and radius

For finitely many active filtrations, the union of the exceptional sets of exponents is
countable. Choose an exponent outside this union in the prescribed interval, then a radius
large enough for every filtration.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration MovingFlags Filter

variable [StateSpace.Facts] {p : Plan}

lemma simultaneous [MeasurementExistence] (f : SelectedScales p) (A : f.I → p.P → StateSpace)
    {β δ : ℝ} (lo : 1 - p.a < β) (hi : β < 1)
    (h : ∀ v, Nonempty (ActiveFiltration (mantle f A v) β δ)) (N : ℕ) :
    ∃ (w : Waist p) (R : ℕ), Nonempty
      (∀ v, Measurement ((f.venue A).batch v) (ramp f) (special f w) N R δ) := by
  choose bad count fire using fun v => MeasurementExistence.measure (h v).some hi N
  have hc : ¬ Set.Ioo (1 - p.a) β ⊆ ⋃ v, bad v := fun sub =>
    lo.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_iUnion count).mono sub))
  obtain ⟨x, ⟨hxl, hxu⟩, hx⟩ := Set.not_subset.mp hc
  let w : Waist p := ⟨x, hxl, hxu.trans hi⟩
  have hR : ∀ᶠ R in atTop, ∀ v : p.P,
      Nonempty (Measurement ((f.venue A).batch v) (ramp f) (special f w) N R δ) :=
    eventually_all.mpr fun v =>
      fire v x w.β_pos hxu (fun hb => hx (Set.mem_iUnion_of_mem v hb))
  obtain ⟨R, hR⟩ := hR.exists
  exact ⟨w, R, ⟨fun v => (hR v).some⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
