module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Spot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Ramp

/-!
# Stable targeting

An anchor prescribes the fixed target (thus fixes the transmission gain)
at a split spot. Stability requires tame polynomiality and pointwise
certainty of both readings on the transition coset.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open LocalWeil GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : QpBar ℓ ≃+* ℂ)

structure Anchor (ℓ : ℕ) [Fact ℓ.Prime] (z : Spot F) where
  t : Target (fieldMask e) z.prime
  away : z.prime.val ≠ ℓ
  time : t.J → QpBar ℓ
  zero : ∀ w : t.J, w.val ∈ AbsGal.wild ℚ_[z.prime.val] → time w = 0


variable [PeriodRings] {e} {z : Spot F}

structure Stable (a : Anchor e ℓ z) (X : FRep (QpBar ℓ) (AbsGal F)) : Prop where
  cool : Cool ι X
  ramp α : Ramp a.time (fun w => fieldMask.toAbs e (a.t.split.loc α w)) X
  hit {g} : a.t.Hit g →
    ∀ v : FinPlace F, v.p = z.prime →
      ∀ w, WeilDegree.deg w = -(a.t.n : ℤ) →
        IsConj (fieldMask.toAbs e g) (placeGal v w) →
        gRead ι X v w = z.geo ι X ∧ aRead K e ι X v w = z.spectral K e ι X

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
