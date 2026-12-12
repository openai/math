module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tensor
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeCross
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightCross

/-! # The cross product respects the mixed Hodge structure -/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Cell
open Geo Groups

variable {K : Type} [Field K] {X Y : Cell (SchFT K)}
    (s : K →+* ℂ) {i j k : ℤ}

lemma barB_crossB (h : i+j=k) (x : X.HB (Sp.pt s) ℂ i) (y : Y.HB (Sp.pt s) ℂ j) :
    (X ⊗ Y).barB s k (crossB (Sp.pt s) ℂ h x y) =
      crossB (Sp.pt s) ℂ h (X.barB s i x) (Y.barB s j y) :=
  coeffS_crossS _ ℂ (starRingEnd ℂ) h x y

variable [Comparison]

lemma crossB_mem_barF {s : K →+* ℂ} {p q : ℤ}
    (h : i+j=k) {x y} (hx : x ∈ X.barF s i p) (hy : y ∈ Y.barF s j q) :
    crossB (Sp.pt s) ℂ h x y ∈ (X ⊗ Y).barF s k (p+q) := by
  rw [mem_barF, barB_crossB]
  exact crossB_mem_F h hx hy


lemma tripleBilinear_crossB (h : i+j=k) :
    TripleBilinear
      (X.W s ℂ i) (X.F s i) (X.barF s i)
      (Y.W s ℂ j) (Y.F s j) (Y.barF s j)
      ((X ⊗ Y).W s ℂ k) ((X ⊗ Y).F s k) ((X ⊗ Y).barF s k)
      (crossB (Sp.pt s) ℂ h) where
  mapW _ _ := Submodule.map₂_le.mpr fun _ hx _ hy => crossB_mem_W h hx hy
  mapF _ _ := Submodule.map₂_le.mpr fun _ hx _ hy => crossB_mem_F h hx hy
  mapG _ _ := Submodule.map₂_le.mpr fun _ hx _ hy => crossB_mem_barF h hx hy

end OAI.NumberTheory.Transcendence.Cell
