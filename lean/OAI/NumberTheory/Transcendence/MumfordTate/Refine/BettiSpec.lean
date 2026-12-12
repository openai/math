module

public import OAI.NumberTheory.Transcendence.Lefschetz.HB
public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Two Betti resolution inputs

* `SmoothAffineResolution`: resolve a cell by a cell of smooth affines,
  even given together with compatible SNC compactification.
* `BottomEffacement`: effacement of cohomology classes on vertices by
  étale covers permits removing the bottom degree in the cell, up
  to passing to a new cell with the same cohomology.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Refine
open Betti Cell

/-- Abbreviation for pullback on Betti cohomology. -/
abbrev pullHB {S : Scheme.{0}} (s : S.pt ℂ) (A : Type) [AddCommGroup A]
    {X Y : Cell (SFT S)} (f : X ⟶ Y) (n : ℤ) : Y.HB s A n →+ X.HB s A n :=
  (Cell.pull (via (SFT.anFunctor s) A) f).H n

def BettiIsoThrough {S : Scheme.{0}} (n : ℤ) {X Y : Cell (SFT S)} (f : X ⟶ Y) : Prop :=
  ∀ (s : S.pt ℂ) (A : Type) [AddCommGroup A],
    ∀ i ≤ n, Function.Bijective (pullHB s A f i)

class SmoothAffineResolution : Prop where
  compact {K : Type} [Field K] [CharZero K] (X : Cell (SchFT K)) (n : ℤ) :
    ∃ (B : Cell (SNC K)) (f : B.map (SnPair.openF _) ⟶ X),
      (∀ i, IsAffine (B.X i).U.X) ∧ BettiIsoThrough n f

theorem SmoothAffineResolution.resolve [SmoothAffineResolution]
    {K : Type} [Field K] [CharZero K] (X : Cell (SchFT K)) (n : ℤ) :
    ∃ (Y : Cell (SchFT K)) (f : Y ⟶ X),
      (∀ i, IsAffine (Y.X i).X) ∧ (∀ i, Smooth (Y.X i).π) ∧ BettiIsoThrough n f := by
  obtain ⟨B, f, ha, h⟩ := SmoothAffineResolution.compact X n
  exact ⟨_, f, ha, fun i ↦ inferInstanceAs (Smooth (B.X i).U.π), h⟩

def LocallyEffaceable {S : Scheme.{0}} (s : S.pt ℂ)
    (A : Type) [AddCommGroup A] (n : ℤ) (X : SFT S) : Prop :=
  ∀ x : (((via (SFT.anFunctor s) A).obj (Opposite.op X)).H n),
    ∃ (Y : SFT S) (f : Y ⟶ X), Etale f.hom ∧ Surjective f.hom ∧
      ((via (SFT.anFunctor s) A).map f.op).H n x = 0

class BottomEffacement : Prop where
  efface {K : Type} [Field K] [CharZero K] (s : (Sp K).pt ℂ) (A : Type) [AddCommGroup A]
    (X : Cell (SchFT K)) (d n : ℤ) (hd : ∀ i, d ≤ X.deg i)
    (he : ∀ i, X.deg i = d → LocallyEffaceable s A (n-d) (X.X i))
    (x : X.HB s A n) :
    ∃ (Y Z : Cell (SchFT K)) (f : Y ⟶ X) (g : Y ⟶ Z), BettiIsoThrough n f ∧
      (∀ i, d < Z.deg i) ∧ pullHB s A f n x ∈ Set.range (pullHB s A g n)

end OAI.NumberTheory.Transcendence.Refine
