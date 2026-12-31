module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Slat.Slats
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Ignite
import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Accord

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open SpinFresh
set_option autoImplicit false

private theorem spinning {D N : Ac.{0}} [Tensor N] [Abel D] [QLinear D]
    {r : N → ℝ} {ℓ} {S : SemiAct D N}
    (spec : S.RotorSpec r ℓ) {Y : N} {v : Spigot Y}
    (h : Fire.Open r v) : Spins S r ℓ v := by
  obtain ⟨_,a,q,epi,rot,rfl⟩ := h
  exact (spins_rotor spec rot).post epi

namespace Slat

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

/-- From a characteristic-zero passive category entering our wires, obtain physical freshness. -/
theorem pulses {N : Ac.{0}} [Tensor N] [QLinear N]
    (J : TFun N (FB C)) {Y : FB C} {v : Spigot Y} (h : Fire.Open size v) :
    Pulses v := by
  have window (w : ℝ) (hw : 0 < w) : Fire.Open rank (drum v w) := by
    have e : v.map (screen C w).toSTFun = drum v w := by
      unfold Spigot.map drum
      exact congrArg (Spigot.mk _) (Mor.seq_aid _)
    rw [← e]
    exact map_open (screen C w).toSTFun (clear hw) h
  have generic : Fire.Open (len (FG C)) (spindle v) := by
    have e : v.map (genT C).toSTFun = spindle v := by
      unfold Spigot.map spindle
      exact congrArg (Spigot.mk _) (Mor.seq_aid _)
    rw [← e]
    exact map_open (genT C).toSTFun (fun X => len_gen X) h
  have q (w : ℝ) := q_given (J.seq (screen C w)) (pulley C w)
  have qgen := q_given (J.seq (genT C)) (ActionA.regular _)
  exact {
    q := q
    qgen := qgen
    open_drum := window
    open_spindle := generic
    window := fun w hw => spinning (drum_law C w hw) (window w hw)
    generic := spinning (spindle_law C) generic
  }

end Slat
end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
