module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.HodgeCoordinates

/-! Reading pin from Tagging, Static.field. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Groups Cell

structure FiberMarkingCriteria : Prop where
  tags {S : Scheme.{0}} {X : Cell (SFT S)} {n : Type} [Fintype n] [DecidableEq n]
    {s : S.pt ℂ} {i : ℤ}
    (b : Basis n ℚ (X.HB s ℚ i)) (M : MHS n)
    {k : Type} [Field k] {y : k →+* ℂ} {u : Sp k ⟶ S} {Y : Cell (SchFT k)}
    (f : Along Y X u) (c : f.IsCart) (e : u.pt (Sp.pt y) = s) :
    Tags s b M ↔
      (∀ w, M.W w = (Y.W y ℂ i w).comap ((f.pullB ℂ i e).comp (readout b))) ∧
      (∀ p, M.F p = (Y.F y i p).comap ((f.pullB ℂ i e).comp (readout b)))
  fits {A : Type} [CommRing A] {X : Cell (SchFT A)} {n : Type}
    [Fintype n] [DecidableEq n] {s : (Sp A).pt ℂ} {i : ℤ} {b : Basis n ℚ (X.HB s ℚ i)}
    {M : MHS n} : FitsMHS s b M ↔ Tags s b M
  coordinates {S : Scheme.{0}} {X : Cell (SFT S)} {n : Type} [Fintype n]
    {s : S.pt ℂ} {i : ℤ} (b : Basis n ℚ (X.HB s ℚ i)) :
    Function.Bijective (readout b)

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
