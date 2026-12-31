module

public import OAI.RepresentationTheory.Langlands.PrincipalDense.Dense
public import OAI.NumberTheory.Langlands.ArchRS.Gamma
public import OAI.NumberTheory.Langlands.Blocks.ParInd
public import OAI.NumberTheory.Langlands.MGL

/-! Dense principal inducing data for the padded second argument. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

open Arch ArchRS

class ArchPadTheory (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    Prop where
  pad {m : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks m ι)
    (τ : ∀ i, HilbDual (MGL (s.size i) K)) (z : ι → ℂ) :
    ∃ χ, (principal χ).SmoothTo
      (s.parInd (fun i => (τ i).rep.detTwist (LocalChar.normPow K (z i)))) ∧
      ∀ {n : ℕ} (π : HilbDual (MGL n K)),
        rawGamma (rawData π.rep) χ =
          ∏ i, (ArchRS.pairGamma π (τ i)).translate (z i)

end OAI.NumberTheory.Langlands.RS
