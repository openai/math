module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.NSys
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Curve
public import OAI.NumberTheory.Transcendence.Curves.Cobar.API

/-! # Path generators for the modular zeta systems

We'll use only the Tate, H¹ of smooth affine curves,
and truncated paths on those curves from a point to itself.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

open Curves

inductive RegPathTest : RSys.Pred qbar (Gauge qbarMap)
  | tate : RegPathTest nTate
  | curve {X : SchFT qbar} (h : IsCurve X) (ha : IsAffine X.X)
      {a : Type} [DecidableEq a] [Fintype a]
      (r : (Cell.single X).Frames qbarMap 1 a) : RegPathTest r.nsys
  | path {X : SchFT qbar} (h : IsCurve X) (ha : IsAffine X.X)
      (y : SFT.base (Sp qbar) ⟶ X) (n : ℕ)
      {a : Type} [DecidableEq a] [Fintype a]
      (r : (Cobar.path y y n).Frames qbarMap 0 a) : RegPathTest r.nsys

lemma RegPathTest.le_isNoriSys [NTateTheory] :
    RegPathTest.Generate ≤ IsNoriSys := by
  refine RSys.Pred.generate_le ?_ tensorClosed_isNoriSys
  intro a _ _ X h
  cases h with
  | tate => exact isNoriSys_nTate
  | curve _ _ r => exact r.isNoriSys_nsys
  | path _ _ _ _ r => exact r.isNoriSys_nsys

end OAI.NumberTheory.Transcendence.MixedTate
