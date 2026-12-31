module

public import OAI.NumberTheory.Langlands.SatakeEq.HasWindows.Windows
public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.FRep.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Frobenius span principle for representations
-/

public section

namespace OAI.NumberTheory.Langlands.SatakeEq.HasWindows

variable {G : Type*} [Group G] [TopologicalSpace G] {s : Set G} (hs : HasWindows s)

include hs

theorem tuple_mem_span {ι : Type*} [Finite ι] (X : ι → FRep ℂ G)
    (hc : ∀ i, (X i).IsContinuous) (g : G) :
    (fun i ↦ (X i).ρ g) ∈ Submodule.span ℂ ((fun x i ↦ (X i).ρ x) '' s) := by
  rw [hs.span]
  · exact Submodule.subset_span (Set.mem_range_self g)
  · intro p
    let b (i) := Module.finBasis ℂ (X i)
    let e := LinearEquiv.piCongrRight fun i ↦ LinearMap.toMatrix (b i) (b i)
    have he : Continuous (fun x ↦ e (fun i ↦ (X i).ρ x)) :=
      continuous_pi fun i ↦ (hc i).matrix (b i)
    refine ((p.comp e.symm.toLinearMap).continuous_of_finiteDimensional.comp he).congr ?_
    intro x
    exact congrArg p (e.symm_apply_apply _)
  · intro a
    refine ⟨LinearMap.mulLeft ℂ (fun i ↦ (X i).ρ a), fun x ↦ ?_⟩
    funext i
    exact (map_mul (X i).ρ a x).symm

theorem sum_char_eq_zero {ι : Type*} [Fintype ι] (X : ι → FRep ℂ G)
    (hc : ∀ i, (X i).IsContinuous) (c : ι → ℂ)
    (h : ∀ g ∈ s, ∑ i, c i * (X i).char g = 0) (g : G) :
    ∑ i, c i * (X i).char g = 0 := by
  let t : (∀ i, Module.End ℂ (X i)) →ₗ[ℂ] ℂ :=
    ∑ i, c i • (LinearMap.trace ℂ (X i)).comp (LinearMap.proj i)
  have ht (x) : (fun i ↦ (X i).ρ x) ∈ LinearMap.ker t ↔
      ∑ i, c i * (X i).char x = 0 := by
    simp [t, FRep.char]
  apply (ht g).mp
  refine Submodule.span_le.mpr ?_ (hs.tuple_mem_span X hc g)
  rintro _ ⟨x, hx, rfl⟩
  exact (ht x).mpr (h x hx)

theorem char_eq {X Y : FRep ℂ G} (hx : X.IsContinuous) (hy : Y.IsContinuous)
    (h : ∀ g ∈ s, X.char g = Y.char g) : X.char = Y.char := by
  funext g
  have hc : ∀ i, (![X, Y] i).IsContinuous := by intro i; fin_cases i <;> assumption
  have := hs.sum_char_eq_zero ![X, Y] hc ![1, -1]
    (fun g hg ↦ by simp [Fin.sum_univ_two, h g hg]) g
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using this

end OAI.NumberTheory.Langlands.SatakeEq.HasWindows
