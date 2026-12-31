module

public import OAI.NumberTheory.Langlands.ArchRS.Gamma
public import OAI.NumberTheory.Langlands.FiniteRS.Gamma
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr

/-! Pair γ with standard character, uniformly in the place. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {n m : ℕ} (π : HilbDual (MGL n K)) (τ : HilbDual (MGL m K))

open Classical in
def pairGamma : MerUnits :=
  if h : IsArch K then ArchRS.pairGamma π τ
  else
    have := (LocalFld.dichotomy K).resolve_left h
    FiniteRS.pairGamma (stdCharacter K) π.toIrr τ.toIrr

theorem pairGamma_arch [IsArch K] :
    pairGamma π τ = ArchRS.pairGamma π τ :=
  dite_eq_left (inferInstance : IsArch K)

theorem pairGamma_nonarch [IsUltrametricDist K] :
    pairGamma π τ = FiniteRS.pairGamma (stdCharacter K) π.toIrr τ.toIrr :=
  dite_eq_right (not_isArch K)

end OAI.NumberTheory.Langlands.RS
