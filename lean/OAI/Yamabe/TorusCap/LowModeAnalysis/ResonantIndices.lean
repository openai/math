module

public import OAI.Yamabe.TorusCap.LowModes.Signs

namespace OAI

/-!
# Indexing the displacement calculation

A probe indexes a complex coordinate. Each has:
* its torus character, giving a resonance condition;
* an eigenvalue shift as the axial reference moves. Dividing this by 4π
  gives the character exponent, except on axial probes (zero shift).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.TorusCap.LowModeAnalysis
open Yamabe.Monopole LowModes Chambers Filter Topology

inductive ModeTest
| axial (a : Axis)
| transverse (a : Axis)
| spin (j : Weight)

namespace ModeTest

def char : ModeTest → (DiagonalTorus →* Circle)
| .axial a => a.char
| .transverse a => a.char
| .spin j => j.char

def weight : ModeTest → (TorusAngles →L[ℝ] ℝ)
| .axial a => a.eval
| .transverse a => a.eval
| .spin j => j.eval

def shift : ModeTest → (TorusAngles →L[ℝ] ℝ)
| .axial _ => 0
| .transverse a => a.eval
| .spin j => j.eval

theorem shift_zero {i : ModeTest} {d : TorusAngles} (h : i.weight d = 0) : i.shift d = 0 := by
  cases i
  · rfl
  · exact h
  · exact h

/-- Acceptance flag (irrelevant off resonance). -/
def Keep (c : Chamber) (t : TorusAngles) : ModeTest → Prop
| .axial _ => False
| .transverse a => a ∉ lows t
| .spin j => j ∉ t.res \ c.plus t

def Resonant (i : ModeTest) (t : TorusAngles) : Prop := i.char t.diag = 1

def Nearby (r t : TorusAngles) : Prop :=
  ∀ i : ModeTest, i.Resonant t ↔ i.Resonant r ∧ i.weight (t-r) = 0

theorem eventually_nearby (r : TorusAngles) : ∀ᶠ t in 𝓝 r, Nearby r t := by
  filter_upwards [Signs.eventually_axes r, Signs.eventually_res r] with t ha hw
  simp only [mem_axes] at ha
  simp only [TorusAngles.mem_res_iff] at hw
  intro i
  cases i with
  | axial a => exact ha a
  | transverse a => exact ha a
  | spin j => exact hw j

theorem keep_displacement {c : Chamber} {r t : TorusAngles} (hr : r ∈ c.cell) (ht : t ∈ c.cell)
    {i : ModeTest} (hi : i.Resonant r) :
    i.Keep c r ↔
      0 < i.shift (t-r) ∨ (i.weight (t-r) = 0 ∧ i.Keep c t) := by
  have aux (x : ℝ) (P Q : Prop) (h : P ↔ x < 0 ∨ (x = 0 ∧ Q)) :
      ¬ P ↔ 0 < x ∨ (x = 0 ∧ ¬ Q) := by
    rw [h]
    rcases lt_trichotomy x 0 with hx|hx|hx
    · simp [hx, hx.not_gt, hx.ne]
    · simp [hx]
    · simp [hx, hx.not_gt, hx.ne']
  cases i with
  | axial a => simp [Keep, shift]
  | transverse a =>
      exact aux (a.eval (t-r)) _ _
        (Signs.lows_displacement hr.1 ht.1 (mem_axes.mpr hi))
  | spin j =>
      exact aux (j.eval (t-r)) _ _
        (Signs.minus_displacement hr ht (TorusAngles.mem_res_iff.mpr hi))

end ModeTest
end Yamabe.TorusCap.LowModeAnalysis

end

end OAI
