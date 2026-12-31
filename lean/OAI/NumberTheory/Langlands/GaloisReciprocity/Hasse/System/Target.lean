module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System.Claims
public import OAI.NumberTheory.Langlands.Params
public import OAI.NumberTheory.Langlands.BridgeDefs
public import OAI.NumberTheory.Langlands.ParamFamily.Euler
public import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
public import OAI.NumberTheory.Langlands.UnitaryCore

/-!
# Hasse–Weil theorem statements
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System

open AlgebraicGeometry.Langlands.EtaleTheory _root_.NumberField GlobalLanglandsGroup

variable [Cohomology] [FiniteDimensionality] [HodgeTrace] [PeriodRings] [LocalWDData]
  {F E : Type} [Field F] [NumberField F] [Field E]
  (L : System F E) (σ : E →+* ℂ) (m : ℕ)
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

/-- Equations of hasse-parameters. -/
structure Matches (A : Isobar F) : Prop where
  finite (v) :
    (((L.rep σ m ι).wd v).fss.map ι.toRingHom).cl =
      ((A.params.finite v).twist (-(m:ℂ)/2)).wd
  infinite (v) :
    (L.blocks σ m ι v).map HodgeBlock.arch =
      ((A.params.infinite v).twist (-(m:ℂ)/2)).archBlocks

structure ParameterClaim : Prop where
  realization : L.Realization σ m ι
  compatible {q : ℕ} [Fact q.Prime] (κ : QpBar q ≃+* ℂ) :
    L.Compatibility σ m ι κ
  isobar : ∃! A, L.Matches σ m ι A
  rank (A) : L.Matches σ m ι A → A.rank = (L.rep σ m ι).dim
  tempered (A) : L.Matches σ m ι A →
    (∀ v, (A.params.finite v).Unitary) ∧ (∀ v, (A.params.infinite v).Unitary)
  agree (A) : L.Matches σ m ι A → ∀ {q : ℕ} [Fact q.Prime] (κ : QpBar q ≃+* ℂ),
    L.Matches σ m κ A

structure FullClaim : Prop extends ParameterClaim L σ m ι, HasseWeil L σ m ι where
  isobar_completion (A) : L.Matches σ m ι A → A.params.euler.HasContinuation ∧
    L.completion σ m ι = A.params.euler.completedCentered.translate (-(m:ℂ)/2)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System
