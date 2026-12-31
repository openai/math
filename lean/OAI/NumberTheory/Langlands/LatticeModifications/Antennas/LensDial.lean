module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Ribbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.See
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.DayAbacus

/-! # Dial matches across lens -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Probe Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {π : U.Branch V}
variable {P : Projector (x.lot U F m) (y.lot V F n) π}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

/-- Year dial pair plus lens-compatible override stamps.
`fits` ensures boundedness for left override readings at their live positions.
Both stamps at the station marker of their years.
-/
structure LensDial (P : Projector (x.lot U F m) (y.lot V F n) π)
    (d : σ → ℕ) (s : Lab.Stencil σ F) where
  src : Dial x U F m d s
  tgt : Dial y V F n d s
  left : Stamp (x.machine m)
  right : Stamp (y.machine n)
  mark₁ : x.AtMark U m F 1 left
  mark₂ : y.AtMark V n F 1 right
  fits : (x.see U F m (Abacus.mk left src.ruler)).Fits
  faces : Faces P left.batch right.batch src.reel tgt.reel

namespace LensDial

variable (l : LensDial P d s)

abbrev srcRig := x.see U F m (Abacus.mk l.left l.src.ruler)
abbrev tgtRig := y.see V F n (Abacus.mk l.right l.tgt.ruler)

abbrev Match (u : P.Band) :=
  Ribbon u l.left.batch l.right.batch l.src.reel l.tgt.reel

end LensDial

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
