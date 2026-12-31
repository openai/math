module

public import OAI.NumberTheory.Langlands.GMMatrix
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Blocks
import OAI.NumberTheory.Langlands.GM.Tannaka
import OAI.NumberTheory.Langlands.Jordan.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Semisimple part in all representations (as in GM.Class)
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module LAG GM
variable {n : Type} [Fintype n] [DecidableEq n]
variable {k : Type} [Field k] [IsAlgClosed k]

private theorem split_ss {G : Type} [Group G] {X : FRep k G} {s : G}
    (hs : End.IsSemisimple (X.ρ s)) : Split X (fun _ : Unit => s) := by
  apply supports_of_span
  rw [← hs.iSup_eigenspace_eq_top]
  exact iSup_le fun x _ hv => Submodule.subset_span
    ⟨fun _ => x,trivial,fun _ => End.mem_eigenspace_iff.mp hv⟩

theorem jordan [CharZero k] {G : Subgroup (Gl n k)}
    (hc : ZClosed k (G : Set (Gl n k))) (x : G) :
    ∃ s : G, Split (taut G) (fun _ : Unit => s) ∧
      ∀ X : FRep k G, X.Algebraic → X.roots s = X.roots x := by
  have h : IsTensorOp (fun X _ => Jordan.ss (X.ρ x)) := {
    natural := fun _ _ f v => (Jordan.semiconj_ss f.toLinearMap
      (fun a => f.isIntertwining _ _ x a) v).symm
    tensor := by
      intros
      rw [FRep.ρ_tensor, Jordan.ss_tensor, TensorProduct.map_tmul]
    one := Jordan.ss_eq_self.mpr End.isSemisimple_id
  }
  obtain ⟨s,p⟩ := h.exists_group hc
  exact ⟨s,split_ss (by rw [p _ (taut_algebraic G)]; exact Jordan.semisimple_ss _),
    fun X a => by unfold FRep.roots FRep.charpoly; rw [p _ a, Jordan.roots_ss]⟩
