module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Taut
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spark

/-!
# Publishing a rig from sparks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe
variable [PricingAPI]

/-- Assay height `high s` chosen before publication. -/
def publishRig (d : ℕ) (m : Meter) (high : ℚ → ℝ) : Rigging where
  meter := m
  bulletin := ⟨fun s z b k η ε => Spark.Works ⟨d,z,b,m,k,η,ε,high s⟩⟩

theorem publishRig_ok [PinionAPI] (d : ℕ) (m : Meter) (high : ℚ → ℝ)
    (ok : m.OK) : (publishRig d m high).OK := by
  refine ⟨ok, ?_⟩
  intro s z b
  obtain ⟨k,l,h⟩ := Spark.obtain d z b
  refine ⟨k,l,?_⟩
  intro η p
  obtain ⟨ε,t⟩ := h m ok η p (high s)
  exact ⟨ε,t.pos,t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
