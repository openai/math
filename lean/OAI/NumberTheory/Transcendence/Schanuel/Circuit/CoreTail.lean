module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Truncation
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.TailLimit
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Existence
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Perturbation

/-!
# Tail estimates on the balanced core

Restrict clip-distance fees despite the loss of lattice structure.
Includes quantitative run displacement and palette.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit.CoreState
open CAT
open scoped unitInterval

open Presentation ShiftedLattice Filter
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}
    {X : ThermalReg w → Type*}
    [Wires X] [∀ A, MetricSpace (X A)] [Anchor X] [IsometricGates X] [∀ A, CAT.Space (X A)]
    [∀ A, Lattice (X A)] [∀ A, Book (X A)] [∀ A, Priced (X A)]

attribute [local instance] clipTail

@[implicit_reducible] def coreFee {A : ThermalReg w} : Tail (CoreState X A) :=
  .ofIsometry val isometry_val

-- Register only for the proofs in this section.
attribute [local instance] coreFee

variable [LatticeAction X]

lemma massFee : MassTail (CoreState X) := by
  have := clipMassTail X
  exact {
    tailNorm_run g x y s := tailNorm_run g x.val y.val s
    tailNorm_pack_right x y z s := tailNorm_pack_right x.val y.val z.val s
  }

variable [MatrixIso.Gallery X]

lemma dist_run_close {A : ThermalReg w} (d : A ⇝ A) {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ i in w.U, ‖d.mat i - 1‖ ≤ Real.exp (-3 * s / w.temp i))
    (x : CoreState X A) :
    dist (run d x) x ≤ 2 * tailNorm (origin X A) x s := by
  rw [tailNorm_comm]
  change dist (run d x.val) x.val ≤
    2 * dist x.val (clip x.val (basePt A) (max s 0))
  rw [max_eq_left hs.le]
  have hfix := MatrixIso.run_of_close d
    (h.mono fun i hi => hi.trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith) (w.temp_pos i).le)))
    (clip_strip x.val (basePt A) hs.le)
  apply (dist_triangle _ (run d (clip x.val (basePt A) s)) _).trans
  rw [dist_run, hfix, two_mul, dist_comm x.val]

variable [∀ A, WSpace (X A)] [∀ A, CompleteSpace (X A)] [∀ A, WOrder (X A)] [PreservesInterpolation X]

omit [LatticeAction X] [MatrixIso.Gallery X] in
lemma wFee {A : ThermalReg w} : WTail (CoreState X A) :=
  haveI : WTail (X A) := clipWTail
  WTail.ofIsometry val isometry_val wMap_val

lemma rowMapFee :
    ∃ P : Leakage.RowMaps (origin X), P.Tailed (fun x y t => tailNorm x y t) := by
  obtain ⟨P,h⟩ := Leakage.exists_rowMaps X
  refine ⟨P, ⟨fun x y t ht g hg => ?_⟩⟩
  change _ ≤ 2 * dist x.val (clip x.val y.val (max t 0))
  rw [max_eq_left ht]
  exact h.shear x y ht g hg

end OAI.NumberTheory.Transcendence.Schanuel.Circuit.CoreState
