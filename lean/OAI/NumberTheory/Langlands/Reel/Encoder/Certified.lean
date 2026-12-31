module

public import OAI.NumberTheory.Langlands.Reel.Encoder
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.ArithmeticGeometry.Langlands.ZpMatRep

/-! # Effective certificate -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Reel.Encoder

open ArithmeticGeometry.Langlands

variable [PeriodRings]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {ℓ : Nat.Primes}

/-- Through all precisions, the encoder comes from a single effective
geometric representation on an integral lattice. -/
def Certified (S : C.Encoder ℓ) : Prop :=
  ∃ M : ZpMatRep ℓ.val (AbsGal ℚ) (Fin S.n),
    M.barRep.Geometric ∧ M.barRep.Effective ∧
    ∀ k σ, S.ρ k ((C.F k).proj σ) = M.red k σ

end OAI.NumberTheory.Langlands.Reel.Encoder
