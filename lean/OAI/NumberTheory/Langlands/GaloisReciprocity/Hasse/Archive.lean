module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Betti
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System.Target
public import OAI.NumberTheory.Langlands.GaloisReciprocity.BettiParameter

/-!
# Hasse theorem statement, including the archimedean dictionary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open Langlands

open _root_.NumberField AlgebraicGeometry.Langlands.EtaleTheory

variable {F E : Type} [Field F] [NumberField F] [Field E]

namespace B

variable (v : InfinitePlace F)

/-- Chosen orientation. -/
def η := (archEmb v.Comp).comp (algebraMap F _)

lemma real (h : absDegree v.Comp = 1) : Opp (η v) (η v) := by
  rw [Opp, η, ← RingHom.comp_assoc, eq_archEmb_of_real h ((starRingEnd ℂ).comp _)]
  exact continuous_star.comp (continuous_archEmb _)

end B

namespace System

variable [Cohomology] [FiniteDimensionality] [HodgeTrace] [PeriodRings] [LocalWDData]
  [BettiDecomp]
  (L : System F E) (σ : E →+* ℂ) (m : ℕ)
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

def Parameter (v : InfinitePlace F) (P : Param (LocalWeil v.Comp)) : Prop :=
  BettiParameter (L.colors σ m (B.η v)) (fun h => L.bar σ m (B.real v h)) P

structure Archive : Prop extends FullClaim L σ m ι where
  dimension (η) (a) :
    L.hodge σ η m a = Module.finrank ℂ ((L.colors σ m η).sector a)
  parameter (v) (P) :
    L.Parameter σ m v P ↔
    (L.blocks σ m ι v).map HodgeBlock.arch = P.archBlocks

end System
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
