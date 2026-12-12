module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NSP
public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup

/-!
# Multiplicative operations

Intermediate test group for pure motives and the Nori gauge.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti

/-- A family of graded automorphisms of complex Betti cohomology, natural for
pullbacks among smooth projective varieties over the algebraic numbers,
compatible with cup products and scaling the projective hyperplane by
inverse Tate character (`chi`). -/
structure Op where
  act (X : SP) (i : ℤ) : X.H ℂ i ≃ₗ[ℂ] X.H ℂ i
  chi : ℂˣ
  pull (X Y : SP) (f : X.alg ⟶ Y.alg) {i : ℤ} (y : Y.H ℂ i) :
    act X i (pullH ℂ (f.an SP.qc) i y) = pullH ℂ (f.an SP.qc) i (act Y i y)
  cup (X : SP) {i j k : ℤ} (h : i + j = k) (x : X.H ℂ i) (y : X.H ℂ j) :
    act X k (cupH h x y) = cupH h (act X i x) (act X j y)
  hyperplane (ι : Type) [Finite ι] [Nonempty ι] (x : (SP.projectiveSpace ι).H ℂ 2) :
    act (SP.projectiveSpace ι) 2 x = (chi : ℂ)⁻¹ • x

lemma Op.unit (g : Op) (X : SP) :
    g.act X 0 (constClass X.pt 1) = constClass X.pt 1 := by
  obtain ⟨x, hx⟩ := (g.act X 0).surjective (constClass X.pt 1)
  have h := g.cup X (zero_add 0) (constClass X.pt 1) x
  rw [one_cupH, hx, cupH_one] at h
  exact h.symm

end OAI.NumberTheory.Transcendence.MixedTate.Andre
