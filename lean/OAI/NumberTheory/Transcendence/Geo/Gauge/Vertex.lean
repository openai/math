module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import OAI.NumberTheory.Transcendence.Groups.GLDiagram

/-!
# Gauge equations as a GL-diagram

Vertices record cells with degree and basis. Redundancy on purpose:
we include all bases with finite index types, which lets us directly
state tests involving matrices in given bases. In individual compatibility
equations we allow composition with arbitrary pullback so we can
recognize arrows without e.g. comparing two cell presentations.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Module Matrix
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] (s : K →+* ℂ)

/-- Cell, degree and Betti basis. -/
structure GaugeVertex where
  X : Cell (SchFT K)
  i : ℤ
  {n : Type}
  [dec : DecidableEq n]
  [fin : Fintype n]
  b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)

attribute [instance] GaugeVertex.dec GaugeVertex.fin

open Cell

namespace GaugeVertex

variable {s} (v w u : GaugeVertex s)

def arrowMatrix {t : ℤ} (h : t + w.i = v.i) (φ : w.X.shift t ⟶ v.X) :
    Matrix w.n v.n ℚ :=
  LinearMap.toMatrix v.b w.b
    ((w.X.shiftB (Sp.pt s) ℚ h).toLinearMap ∘ₗ pullB (Sp.pt s) ℚ _ φ)

def pairMatrix (h : v.i + w.i = u.i) (φ : u.X ⟶ v.X ⊗ w.X) :
    Matrix u.n (v.n × w.n) ℚ :=
  LinearMap.toMatrix (v.b.tensorProduct w.b) u.b
    (pullB (Sp.pt s) ℚ _ φ ∘ₗ TensorProduct.lift (crossB (Sp.pt s) ℚ h))

def Arrow (f : Matrix w.n v.n ℚ) : Prop :=
  ∃ (t : ℤ) (h : t + w.i = v.i), ∃ φ, v.arrowMatrix w h φ = f

def Pair (f : Matrix u.n (v.n × w.n) ℚ) : Prop :=
  ∃ (h : v.i + w.i = u.i), ∃ φ, v.pairMatrix w u h φ = f

variable {X Y : Cell (SchFT K)} {i j k : ℤ}
variable {m n r : Type} [DecidableEq m] [Fintype m]
  [DecidableEq n] [Fintype n] [DecidableEq r] [Fintype r]

lemma arrow_pull (b : Basis m ℚ (X.HB (Sp.pt s) ℚ i))
    (c : Basis n ℚ (Y.HB (Sp.pt s) ℚ i)) (φ : Y ⟶ X) :
    Arrow ⟨X, i, b⟩ ⟨Y, i, c⟩
      (LinearMap.toMatrix b c (pullB (Sp.pt s) ℚ i φ)) := by
  refine ⟨0, zero_add _, Y.shiftZeroIso.hom ≫ φ, ?_⟩
  unfold arrowMatrix
  apply congrArg
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, pullB, pullS_comp, LinearMap.comp_apply]
  exact Y.shiftS_zero ..

lemma arrow_id : v.Arrow v 1 := by
  have := arrow_pull v.b v.b (𝟙 v.X)
  rwa [pullB, pullS_id, LinearMap.toMatrix_id] at this

lemma arrow_shift {t : ℤ} (h : t+j=i)
    (b : Basis m ℚ ((X.shift t).HB (Sp.pt s) ℚ i))
    (c : Basis n ℚ (X.HB (Sp.pt s) ℚ j)) :
    Arrow ⟨X.shift t, i, b⟩ ⟨X, j, c⟩
      (LinearMap.toMatrix b c (X.shiftB (Sp.pt s) ℚ h).toLinearMap) := by
  refine ⟨t, h, 𝟙 _, ?_⟩
  simp [arrowMatrix, pullB, pullS_id]

lemma pair_cross (h : i+j=k)
    (b : Basis m ℚ (X.HB (Sp.pt s) ℚ i))
    (c : Basis n ℚ (Y.HB (Sp.pt s) ℚ j))
    (d : Basis r ℚ ((X ⊗ Y).HB (Sp.pt s) ℚ k)) :
    Pair ⟨X, i, b⟩ ⟨Y, j, c⟩ ⟨X ⊗ Y, k, d⟩
      (LinearMap.toMatrix (b.tensorProduct c) d
        (TensorProduct.lift (crossB (Sp.pt s) ℚ h))) := by
  refine ⟨h, 𝟙 _, ?_⟩
  simp [pairMatrix, pullB, pullS_id]

end GaugeVertex

def gaugeDiagram : Groups.GLDiagram (GaugeVertex.n (s := s)) ℚ where
  fixed _ := False
  arr := GaugeVertex.Arrow
  pair := GaugeVertex.Pair
  identity := GaugeVertex.arrow_id

end OAI.NumberTheory.Transcendence
