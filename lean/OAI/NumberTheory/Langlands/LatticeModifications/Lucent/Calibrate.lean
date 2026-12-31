module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Annual

/-!
# Sharp via annual calibration

Configuration of an annual test in the excess case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Crystal

/-- Year parameters of a sharpness test. Depth width is `depth`; fee
width is `width`; unit rescales by `(width/depth)^d`. -/
structure Run (J : Type) where
  year : UFrame J
  choice : J → ℕ
  depth : J → ℝ
  width : J → ℝ
  depth_pos (j) : 0 < depth j
  width_pos (j) : 0 < width j

namespace Run
universe u
variable {J : Type} (R : Run J)

/-- One rack in each year. -/
def depot (_ : Run J) : Depot J where
  racks _ := Unit

def unit (d : ℕ) (j) := (R.width j / R.depth j) ^ d

variable {I : Type u} {U : UFrame I} (v : Viewport U)
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  (X : ℕ → Aerial C)

def book (d : ℕ) : Annual U R.year R.depot C :=
  stretched _ _ v (fun j => X (R.choice j)) R.width (R.unit d)
    R.width_pos (fun j => pow_pos (div_pos (R.width_pos j) (R.depth_pos j)) _)

variable {ι F : Type} [Fintype ι]

def pages (D : ∀ n, Chart ι F ((X n).Pic v)) :
    (R.book v X (Fintype.card ι)).Shelf ι F :=
  fun j _ s z h => D (R.choice j) s (R.depth j • z) (R.width j * h)

end Run

universe u
variable {I : Type u} {U : UFrame I} (v : Viewport U)
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  {ι F : Type} [Fintype ι] [Preorder F] [Zero F]

/-- Calibration premise to certify a sharp bound. Any clear
limiting chart (for a nonempty region) must have coefficient ≤ claim. -/
def Calibrated (K : Set (ι → ℝ)) (δ : F → ℝ)
    (X : ℕ → Aerial C) (D : ∀ n, Chart ι F ((X n).Pic v)) (claim : ℝ) :=
  K.Nonempty → ∀ {J : Type} (R : Run J) D' c, ClearChart K δ D' c →
    (R.book v X (Fintype.card ι)).Binds (wing K) (R.pages v X D) D' →
    c ≤ claim

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
