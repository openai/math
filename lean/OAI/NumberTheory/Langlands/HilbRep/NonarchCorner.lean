module

public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.HilbRep.Corner
import OAI.NumberTheory.Langlands.HilbRep.PI.SmoothToCorner
import OAI.NumberTheory.Langlands.SmRep.SmUniform
import OAI.Topology.Langlands.TotallyDisconnected
import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable

/-! # Unitary admissibility and existence of corners: nonarchimedean case -/

public section
namespace OAI.NumberTheory.Langlands.HilbRep

open Topology.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ} {π : HilbRep (MGL n K)}

private theorem mk_corner (hu : π.Unitary) {J : Subgroup (MGL n K)} (hJ : IsCO J) :
    Corner π (π.res J).avg :=
  PI.corner_avg hu hJ (SmRep.uniform_mgl J hJ.isOpen)

theorem nonarch_corner (hu : π.Unitary) [Nontrivial π] :
    ∃ e, Corner π e ∧ e ≠ 0 := by
  by_contra! h
  obtain ⟨x,hx⟩ := exists_ne (0 : π)
  apply hx
  refine isClosed_singleton.closure_subset (π.mem_closure_of_avg (S := {0}) x ?_)
  intro J hJ
  exact DFunLike.congr_fun (h _ (mk_corner hu hJ)) x

private theorem nonarch_admiss (hu : π.Unitary) (hi : π.Irred) :
    π.sm.Admissible := by
  apply π.sm_admissible_iff.mpr
  intro L hL
  obtain ⟨J,hJ,h⟩ := exists_isCO_le (hL.mem_nhds L.one_mem)
  have := isCompact_iff_compactSpace.mp hJ.isCompact
  have : FiniteDimensional ℂ (π.fixed J) := by
    rw [← π.range_avg]
    exact (mk_corner hu hJ).finite_range hi hu
  exact Submodule.finiteDimensional_of_le (π.fixed_antitone (show J ≤ L from h))

theorem nonarch_theory : HasNonarchAdmissibility where
  theory hu hi := ⟨nonarch_admiss hu hi, hi.sm (nonarch_admiss hu hi)⟩

end OAI.NumberTheory.Langlands.HilbRep
