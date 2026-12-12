module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ActionLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stable
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Retraction

/-!
# Gate laws persist in stabilization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

universe v

variable (X : ThermalReg w → Type v) [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]
    [∀ a, MetricSpace (X a)] [LatticeAction X] [∀ a, Priced (X a)]
    [∀ a, CAT.Space (X a)] [Anchor X] [Gallery X] [Stabilize.{1,v}]

instance : Gallery (Stable X) where
  span := by
    intro A B d g h k r s t hm x
    rw [← shift_zero (run d x)]
    refine Stable.shift_run_le_sup3 d g h k _ _ _ _ ?_ x
    intro C y
    rw [shift_zero]
    refine Gallery.span _ _ _ _ _ _ _ ?_ y
    filter_upwards [hm] with i hi
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := hi
    exact ⟨a,b,c,ha,hb,hc, by simp only [e, add_kronecker, smul_kronecker]⟩
  origin := by
    intro A B d r h
    rw [← Stable.pure_basePt, ← Stable.pure_basePt (A := B),
      ← Stable.pure_run, ← Stable.pure_shift, Stable.pure_le]
    exact Gallery.origin d r h
