module

public import OAI.NumberTheory.Langlands.Blocks.ParInd
public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.BZ.Blocks
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr
public import OAI.NumberTheory.Langlands.HilbRep.LocalSmooth
public import OAI.NumberTheory.Langlands.MGL

/-!
# Cuspidal support and pure vectors

By "support" here we only mean the compatibility data supplied by constant terms:
supercuspidal supports at finite places, and dense maps *from* induction at infinity.
The shifts are real. No uniqueness claim.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

/-- Blocks of unitary cusps with real shifts. -/
structure CuspBlocks (F : Type) [Field F] [NumberField F] (n : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  [order : LinearOrder ι]
  s : Blocks n ι
  pos (i) : 0 < s.size i
  τ (i) : UCusp F (s.size i)
  b : ι → ℝ

attribute [instance] CuspBlocks.fintype CuspBlocks.order

/-- Normalized lower induction. -/
def CuspBlocks.ind (D : CuspBlocks F n) (v : InfinitePlace F) :
    HilbRep (MGL n v.toPlace.Comp) :=
  D.s.parInd fun i ↦ ((D.τ i).loc v).rep.detTwist (LocalChar.normPow _ (D.b i))

/-- Support data. -/
structure CuspSupport (σ : HilbDual G) where
  D : CuspBlocks F n
  finite (v : FinPlace F) :
    (σ.loc v).toIrr.support = ∑ i, (((D.τ i).loc v).toIrr.nu (D.b i)).support
  arch (v : InfinitePlace F) : (D.ind v).Smooth →L[ℂ] (σ.loc v).rep.Smooth
  dense (v) : DenseRange (arch v)
  intertwines (v g x) :
    arch v ((D.ind v).sρ g x) = (σ.loc v).rep.sρ g (arch v x)

/-- The archimedean vectors lift along these maps. -/
def CuspSupport.Lifts {σ : HilbDual G} (S : CuspSupport σ)
    (x : ∀ v, (σ.loc v).rep) : Prop :=
  ∀ v : InfinitePlace F, ∃ y, (σ.loc v).rep.sVal (S.arch v y) = x v

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
