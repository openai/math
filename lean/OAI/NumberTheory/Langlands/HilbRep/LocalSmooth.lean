module

public import OAI.NumberTheory.Langlands.HilbRep.Sm
public import OAI.NumberTheory.Langlands.HilbRep.Vector
public import OAI.LieTheory.Langlands.Lie
import OAI.NumberTheory.Langlands.LocalFieldIntegers

/-!
# Smooth local vectors unified across finite and infinite places

This is only the underlying subspace (e.g. for membership assertions).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}
  (π : HilbRep (MGL n K))

open Classical in
/-- Local smooth vectors: Lie-smooth in the archimedean case and fixed by
an open subgroup in the nonarchimedean case. -/
def localSmooth : Submodule ℂ π :=
  if _ : IsArch K then π.sVal.range else π.smSub

theorem localSmooth_arch [IsArch K] : π.localSmooth = π.sVal.range :=
  dite_eq_left (inferInstance : IsArch K)

theorem localSmooth_nonarch [IsUltrametricDist K] : π.localSmooth = π.smSub :=
  dite_eq_right (not_isArch K)

theorem smVal_mem_localSmooth [IsUltrametricDist K] (x : π.sm) :
    π.smVal x ∈ π.localSmooth := by
  rw [localSmooth_nonarch]
  exact (x : π.smSub).property

theorem sVal_mem_localSmooth [IsArch K] (x : π.Smooth) :
    π.sVal x ∈ π.localSmooth := by
  rw [localSmooth_arch]
  exact ⟨x, rfl⟩

theorem ρ_mem_localSmooth (g : MGL n K) {x : π} (hx : x ∈ π.localSmooth) :
    π.ρ g x ∈ π.localSmooth := by
  rcases LocalFld.dichotomy (K := K) with h | h
  · rw [localSmooth_arch] at hx
    obtain ⟨y, rfl⟩ := hx
    exact π.sVal_mem_localSmooth (π.sρ g y)
  · rw [localSmooth_nonarch] at hx
    let y : π.sm := (⟨x, hx⟩ : π.smSub)
    exact π.smVal_mem_localSmooth (π.sm.ρ g y)

end OAI.NumberTheory.Langlands.HilbRep
