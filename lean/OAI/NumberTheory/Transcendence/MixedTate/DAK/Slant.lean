module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreBMat
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated

/-!
# Slant certificate (interface)
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open DAgm Cell Modular.Segre BMat KTheory.Stable

namespace Slant

variable {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev baseCell (L : Cell (BMat k ι)) := L.map (BMat.forget k ι)

abbrev baseMapCell {L D : Cell (BMat k ι)} (f : L ⟶ D) : baseCell L ⟶ baseCell D :=
  Cell.mapMap _ f

abbrev viaDiag (L : Cell (BMat k (Fin 1))) (s : Finset ι) {D : Cell (BMat k ι)}
    (b : L.map (Rho.diag s).push ⟶ D) : baseCell L ⟶ baseCell D :=
  (L.mapCompIso (Rho.diag s).push (BMat.forget k ι)).hom ≫ baseMapCell b

end Slant

open Slant
open scoped Matrix

/-- Slant certificate. -/
def Slant : Prop :=
  ∀ {k : Type} [Field k] [CharZero k]
    (Y : SmFT k) [IsAffine Y.X] (j : ℕ) (_ : 0 < j)
    (L : Cell (BMat k (Fin 1)))
    (p : baseCell L ⟶ Cell.single (SmFT.base k))
    (x : (Q k).obj ((Cell.single Y).shift j) ⟶ (Q k).obj (baseCell L)) (n : ℕ),
    ∀ᶠ r in atTop,
      ∃ (μ : Finset (Rows r) → ℚ)
        (D : Cell (BMat k (Rows r)))
        (ε : baseCell D ⟶ Cell.single (SmFT.base k))
        (S : Cell (SingleObj (GL (Rows r) (Func Y))))
        (a : S.map (BMat.single _ Y) ⟶ D)
        (b : ∀ s : Finset (Rows r), L.map (Rho.diag s).push ⟶ D)
        (y : (Q k).obj ((Cell.single Y).shift j) ⟶
          (Q k).obj (baseCell (S.map (BMat.single _ Y)))),
        (∑ s, μ s * s.card = 1) ∧
        (∀ l ∈ Finset.Icc 2 n, ∑ s, μ s * (s.card : ℚ) ^ l = 0) ∧
        (∀ i, 0 ≤ D.deg i) ∧
        (∀ i, 0 ≤ S.deg i ∧ S.deg i ≤ j) ∧
        (∀ s, viaDiag L s (b s) ≫ ε = p) ∧
        y ≫ (Q k).map (baseMapCell a) =
          ∑ s, μ s • (x ≫ (Q k).map (viaDiag L s (b s)))

end OAI.NumberTheory.Transcendence.MixedTate.DAK
