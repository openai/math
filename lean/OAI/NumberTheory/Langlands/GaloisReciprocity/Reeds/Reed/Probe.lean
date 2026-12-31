module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Bands
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Isobar

/-! # Odd-length probe proposition -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open _root_.NumberField Filter

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- Specification for one X working simultaneously at all v over q, all comparisons.
Geometric weight here means negative arithWeight. -/
structure Reed (q : Nat.Primes) (n : ℕ) (X : FRep (QpBar p) (AbsGal F)) : Prop where
  geometric : X.Geometric
  simple : X.Simple
  weight : X.arithWeight = 0
  dim : X.dim = n+1
  labels (τ) : X.ht τ = series n
  actual (ι : QpBar p ≃+* ℂ) (v : FinPlace F) (hv : v.p = q) :
    ((X.wd v).map ι.toRingHom).cl = (Param.sp 1 n).wd
  automorphic (ι : QpBar p ≃+* ℂ) :
    ∃ π : UCusp F (n+1),
      (∀ᶠ v in cofinite, π.satake v = (X.gFrobRoots v).map ι) ∧
      ∀ v : FinPlace F, v.p = q → π.params.finite v = Param.sp 1 n

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
