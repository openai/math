module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Tate
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Field Tate motivic cohomology input for MT

Rational, effective.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory NumberField

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open DAgm Cell

/-- Field motivic cohomology group. -/
abbrev TGroup (k : Type) [Field k] (j : ℤ) (n : ℕ) :=
  (Q k).obj ((𝟙_ (Cell _)).shift j) ⟶ (Q k).obj (Tpow k n)

/-- Interface on field motivic cohomology; also Gm-additivity. -/
class FieldFacts : Prop where
  torusMul (k : Type) [Field k] [CharZero k] :
    (Q k).map (singleMap (SmFT.torusMul k)) =
      (Q k).map (singleMap (SmFT.fst _ _)) + (Q k).map (singleMap (SmFT.snd _ _)) -
      (Q k).map (singleMap (SmFT.toBase _ ≫ SmFT.torusPt 1))

  negative (k : Type) [Field k] [CharZero k] {j : ℤ} (hj : j < 0) (n : ℕ) :
    Subsingleton (TGroup k j n)

  zero_ne (k : Type) [Field k] [CharZero k] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (TGroup k 0 n)

  unit (k : Type) [Field k] [CharZero k] :
    Function.Bijective (fun q : ℚ => q • 𝟙 ((Q k).obj (𝟙_ _)))

  one_ne (k : Type) [Field k] [CharZero k] {n : ℕ} (hn : n ≠ 1) :
    Subsingleton (TGroup k 1 n)

  kummer_span {k : Type} [Field k] [CharZero k]
      (x : (Q k).obj (𝟙_ _) ⟶ (Q k).obj (L k)) :
    ∃ (q : ℚ) (u : kˣ), x = q • (Q k).map (kummer u)

  bound (k : Type) [Field k] [NumberField k] [IsTotallyComplex k]
      {j : ℕ} (hj : 2 ≤ j) :
    Module.Finite ℚ (DirectSum ℕ (TGroup k j)) ∧
      Module.finrank ℚ (DirectSum ℕ (TGroup k j)) ≤
        if Even j then 0 else Fintype.card (InfinitePlace k)

end OAI.NumberTheory.Transcendence.MixedTate.DAK
