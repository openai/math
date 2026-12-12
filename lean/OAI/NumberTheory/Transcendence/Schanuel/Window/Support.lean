module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT
public import OAI.NumberTheory.Transcendence.Schanuel.Disk.Supports
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction

/-!
# Support principle for disks

Given values x on a *finite* circle grid, uniformly strip-bounded,
make a pad interpolating these data, in an auxiliary tensor register:

* controlled by two nearby values at any boundary point
  (even allowing an ultrafamily z of points tending to it)
* nearly the average volume or better at 0
* nearly the same strip bound throughout

Supports the metric disk theory; cf. MH C.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Presentation ShiftedLattice Circuit Disk Filter
open scoped Topology

class Supports : Prop where
  exists_pad : ∀ {ι : Type} [Sound] [HasCellAction] {W : Env ι}
    {X : ThermalReg W.thermalScale} {a : ℕ}, 0 < a →
    ∀ (x : Fin a → Cell W X) (y : Cell W X) {R : ℝ},
    (∀ b, Strip (x b) y R) →
    ∀ {ε : ℝ}, 0 < ε →
    ∃ (A : ThermalReg W.thermalScale) (S : Pad W (A ◇ X)),
      (∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) →
        Strip (S z) (cellO W A ⊠ y) (R+ε)) ∧
      (∑ b, vol (x b)) / a - ε ≤ vol (S 0) ∧
      ∀ (z₀ : Circle) (z : ι → Circle), Tendsto z W.U (𝓝 z₀) →
        ∃ b c : Fin a, dist (sample b) z₀ ≤ 10/a ∧ dist (sample c) z₀ ≤ 10/a ∧
          S (fun i => z i) ≤ shift (cellO W A ⊠ (x b ⊔ x c)) ε

end OAI.NumberTheory.Transcendence.Schanuel.Window
