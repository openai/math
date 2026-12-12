module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellRelations
public import Mathlib.Analysis.Calculus.DiffContOnCl

/-!
# Pads

A pad is a holomorphic family, obtained from a fixed cell by holomorphic
output matrices. These will serve as approximate supports of the solution
of a disk problem.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Disk
open Presentation Metric

variable {ι : Type} [Sound]

/-- A family of cells on the closed disk.

The output matrix at each index must be holomorphic through the boundary.
It must also map the fixed source cell onto the output cell, with bounded
fare and bounded-fare right inverse. The latter conditions on the matrix
are cloud conditions, imposed allowing even index-dependent disk arguments.
-/
structure Pad (W : Env ι) (A : ThermalReg W.thermalScale) where
  val : (ι → ℂ) → Cell W A
  src : ThermalReg W.thermalScale
  x : Cell W src
  mat : ∀ i, ℂ → Matrix (A i) (src i) ℂ
  hol : ∀ i j k, AnalyticOnNhd ℂ (fun z => mat i z j k) (closedBall 0 1)
  cost : ℝ
  boundedSurj : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → BoundedSurj W.thermalScale src A (fun i => mat i (z i)) cost
  pushes : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Pushes x (val z) (fun i => mat i (z i))

namespace Pad
variable {W : Env ι} {A : ThermalReg W.thermalScale} (S : Pad W A)

instance : CoeFun (Pad W A) (fun _ => (ι → ℂ) → Cell W A) := ⟨val⟩

theorem diff_entry (i j k) :
    DiffContOnCl ℂ (fun z => S.mat i z j k) (ball 0 1) :=
  (S.hol i j k).differentiableOn.diffContOnCl_ball Set.Subset.rfl

theorem peer : ComparableDims W.thermalScale S.src A :=
  (S.pushes 0 (by simp)).peer

theorem surj (i) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Surj (S.mat i z) :=
  (S.pushes (fun _ => z) (fun _ => hz)).surj i

/-- Pull back by a family of disks. -/
def comp (f : ι → ℂ → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ i, Set.MapsTo (f i) (closedBall 0 1) (closedBall 0 1)) :
    Pad W A where
  val z := S (fun i => f i (z i))
  src := S.src
  x := S.x
  mat i := S.mat i ∘ f i
  hol i j k := (S.hol i j k).comp (hf i) (hm i)
  cost := S.cost
  boundedSurj _ h := S.boundedSurj _ (fun i => mem_closedBall_zero_iff.mp (hm i
      (mem_closedBall_zero_iff.mpr (h i))))
  pushes _ h := S.pushes _ (fun i => mem_closedBall_zero_iff.mp (hm i
      (mem_closedBall_zero_iff.mpr (h i))))

end Pad
end OAI.NumberTheory.Transcendence.Schanuel.Disk
