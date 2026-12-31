module

public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.LocalFieldDegree

/-!
# Residue table output API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {R : Type} [CommRing R]

/-- Information recovered from a table (c is the good-prime power data). -/
structure LiftSpec (good : Set Nat.Primes) (r : ℕ)
    (c : Nat.Primes → ℤ → R) (f : AbsGal ℚ → R) : Prop where
  cyclic (x y) : f (x*y) = f (y*x)
  loc_const : IsLocallyConstant f
  reads (v : FinPlace ℚ) (hv : v.p ∈ good) (σ : AbsGal v.Comp) (n : ℤ)
    (h : (AbsGal.degree _ σ).toAdd = n) :
    f (v.loc.galMap σ) = c v.p n
  unramified (v : FinPlace ℚ) (hv : v.p ∈ good) (σ : AbsGal v.Comp)
    (h : AbsGal.degree _ σ = 1) (x) : f (x * v.loc.galMap σ) = f x
  finite_span : Finite (Submodule.span R (Set.range (fun y x => f (x*y))))
  card_span : Nat.card (Submodule.span R (Set.range (fun y x => f (x*y)))) ≤ Nat.card R ^ r

/-- The recovered interpolation statement. -/
def TableLift (good : Set Nat.Primes) (r : ℕ) (c : Nat.Primes → ℤ → R) : Prop :=
  ∃ f, LiftSpec good r c f

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
