module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Preliminary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionAPI
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.SatakeLaw

import OAI.NumberTheory.Langlands.UCusp.SatakeLaws
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PreliminarySolution

/-! Preliminary matching via solution packets. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open ArithmeticShtukas

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  [Stabilizers K] [PrimeDistribution K]
  [HasSolutions K] [HasFlath] [Satake.Law]

open SatakeEq

theorem preliminary : Preliminary K ι := by
  intro n _ π
  obtain ⟨m,h1,h⟩ := HasSolutions.unitary (K := K) ι π
  have hne : m ≠ 0 := by rintro rfl; simp at h1
  have hm : IsSolution (motionPlacements K ι) (firstPowers n) π.satake m := by
    refine ⟨h.1,(h.2).mono fun _ hk ↦ hk.mono fun _ hv f hf ↦ ?_⟩
    obtain ⟨g,hg,e⟩ := hv f hf
    exact ⟨g,hg,fun a _ ↦ e a (Set.mem_univ _)⟩
  obtain ⟨P,-,hP⟩ := preliminary_solution
    (π.eventually_spherical.mono fun _ h ↦ ⟨π.satake_card h,π.satake_nonzero h⟩) hne hm
  exact ⟨P,hP⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
