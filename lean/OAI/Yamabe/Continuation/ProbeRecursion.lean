module
public import OAI.Yamabe.Continuation.ProbeRepresentation
public import OAI.Yamabe.Monopole.PrescriptionPullbackDef
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps

namespace OAI

/-!
# Resolvent probe grammar
-/

@[expose] public section
noncomputable section

namespace Yamabe.Continuation.ResolventProbe
open Manifolds Monopole

variable {X : Type} [TopologicalSpace X] [Space X]

/-- A starting prescription for a resolvent probe. Its eventual inputs will
be self-dual curvature and positive spinor. -/
structure InitialSource (P : Bundle X SO4) where
  f : X → InputFiber → AuxiliaryFiber
  regular_source : Prescription.SmoothEquivariantOn P inRep uRep f Set.univ
  bounded : ∃ C : ℝ, ∀ x y, ‖f x y‖ ≤ C

/-- A probe word: start with the resolvent applied to a starting prescription,
then apply any finite number of iterations scalar multiplication followed by
resolvent. -/
inductive IteratedProbe (P : Bundle X SO4)
  | start (ε : {ε : ℝ // 0 < ε}) (f : InitialSource P)
  | more (ε : {ε : ℝ // 0 < ε}) (a : {a : X → ℝ // Smooth ⊤ a}) (s : IteratedProbe P)

/-- Final prescription yielding a source term in the equation.
It accepts positive spinor and a finite tuple of probe results, and must
vanish when all probe trilinear values are zero as well as for large spinor. -/
structure OutputFunction (P : Bundle X SO4) (ι : Type) [Fintype ι] where
  f : X → Spinor × ProbeTuple ι → EquationFiber
  regular_output : Prescription.SmoothEquivariantOn P (finishRep ι) outRep f Set.univ
  vanish : ∀ x (y : Spinor × ProbeTuple ι), (∀ i, AuxiliaryFiber.tri (y.2 i) = 0) → f x y = 0
  large : ∃ M : ℝ, ∀ x (y : Spinor × ProbeTuple ι), M < ‖y.1‖ → f x y = 0

structure Source (P : Bundle X SO4) where
  seeds : Finset (IteratedProbe P)
  finish : OutputFunction P (↥seeds)

namespace IteratedProbe

variable {P : Bundle X SO4}

def scale : IteratedProbe P → ℝ
| start ε _ => ε
| more ε _ _ => ε

def tail : IteratedProbe P → IteratedProbe P
| start ε f => start ε f
| more _ _ s => s

/-- Right hand side for the resolvent at this probe. Inputs are self-dual
curvature, positive spinor, and the field computed at the tail (if needed). -/
def rhs : IteratedProbe P → X → InputFiber × AuxiliaryFiber → AuxiliaryFiber
| start _ f => fun x y => f.f x y.1
| more _ a _ => fun x y => a.val x • y.2

open Classical in
def dependencies : IteratedProbe P → Finset (IteratedProbe P)
| start ε f => {start ε f}
| more ε a s => insert (more ε a s) s.dependencies

theorem eps_pos (s : IteratedProbe P) : 0 < s.scale := by
  cases s with
  | start ε _ => exact ε.property
  | more ε _ _ => exact ε.property

theorem mem_deps (s : IteratedProbe P) : s ∈ s.dependencies := by
  classical cases s <;> simp [dependencies]

theorem tail_mem_deps {s t : IteratedProbe P} (h : t ∈ s.dependencies) : t.tail ∈ s.dependencies := by
  classical
  induction s with
  | start =>
    simp only [dependencies, Finset.mem_singleton] at *
    subst t
    rfl
  | more ε a s ih =>
    rw [dependencies, Finset.mem_insert] at h ⊢
    rcases h with rfl | h
    · exact Or.inr s.mem_deps
    · exact Or.inr (ih h)

theorem rhs_good (s : IteratedProbe P) :
    Prescription.SmoothEquivariantOn P (inRep.prodGL uRep) uRep s.rhs Set.univ := by
  let B := P.push SpinGaugeGroup.split
  cases s with
  | start _ f =>
    rw [rhs]
    refine ⟨fun x hx g v => f.regular_source.eqv x hx g v.1, fun x hx => ?_⟩
    exact (f.regular_source.smooth x hx).comp (Bundle.smoothFiberMapWithin_fst (P := B.push inRep) (Q := B.push uRep))
  | more _ a _ =>
    rw [rhs]
    refine ⟨fun x _ g v => ?_, fun x _ => ?_⟩
    · exact (map_smul (uRep (SpinGaugeGroup.gauge g)) (a.val x) v.2).symm
    · exact (Bundle.smoothFiberMapWithin_snd (P := B.push inRep) (Q := B.push uRep)).smul_left (a.property x)

end IteratedProbe
end Yamabe.Continuation.ResolventProbe

end

end

end OAI
