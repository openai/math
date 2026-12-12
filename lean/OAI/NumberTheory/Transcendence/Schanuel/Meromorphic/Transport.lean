module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.MarkedPoint
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic
public import OAI.Analysis.PermutationMatrix
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Analytic
public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}

variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
open PowerSeries

/-- Slot i in the expansion at x of section b times input monomial
`(w-q)^j`. -/
def slot (x : A.Pt (algebraMap k ℂ)) (b : A) (q : ℂ) (j i : ℕ) : ℂ :=
  coeff i (A.taylor x b * (X + C (A.z x - q)) ^ j)

/-- From sheet x to sheet y, via the frame.
Input w-polynomial `(w-q)^j`, frame truncation at x to length
2D in powers of `(w-x)`, evaluation at y to mode i. -/
def sheet (x y : A.Pt (algebraMap k ℂ)) (q : ℂ) (D j i : ℕ) : ℂ :=
  ∑ b : Fin A.deg, ∑ r ∈ Finset.range (2*D),
    slot x (A.traceDual A.basis b) q j r * slot y (A.basis b) (A.z x) r i

def wave [DecidableEq Z] (p w : Point A Z) (q : ℂ) (D j i : ℕ) : Matrix Z Z ℂ :=
  (A.deg : ℂ)⁻¹ • ∑ x : p.Sheets, ∑ y : w.Sheets,
    sheet x.val y.val q D j i • (w.mark y * (p.mark x)⁻¹).pmat ℂ

end Build

def sheetTransport [DecidableEq Z] (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) :
    Matrix Z (Fin D × Z) ℂ :=
  .of fun b j => Build.wave p w q D j.1 0 b j.2

def exactTransport [DecidableEq Z] (p q : Point A Z) (D : ℕ) :
    Matrix (Fin D × Z) (Fin D × Z) ℂ :=
  .of fun i j => Build.wave p q q.z D j.1 i.1 i.2 j.2

/-- Allowable blocks of gates built from markings of p and w. -/
def Band [DecidableEq Z] (p w : Point A Z) : Submodule ℂ (Matrix Z Z ℂ) :=
  Submodule.span ℂ {M | ∃ (x : p.Sheets) (y : w.Sheets),
    (w.mark y * (p.mark x)⁻¹).pmat ℂ = M}

structure Vertex (A : Cover L) (Z : Type u) extends Point A Z where
  slope : ℂ

def Vertex.atZ (P : Vertex A Z) (s : ℂ) : Point A Z :=
  P.move (P.z + s * P.slope)

def trip [DecidableEq Z] (P Q : Vertex A Z) (D M : ℕ) :
    Matrix (Fin D × Z) (Fin D × Z) (Polynomial ℂ) :=
  .of fun i j => PowerSeries.trunc (M+1) (taylorSeries 0 fun s =>
    exactTransport (P.atZ s) (Q.atZ s) D i j)

open Places in
def Vertex.Mirror {L : Line ℚ} {A : Cover L}
    (σ : Arch) (e f : Perm Z) (P P' : Vertex A Z) : Prop :=
  σ P.z = P'.z ∧ σ P.slope = P'.slope ∧
  ∀ (x : P.Sheets) (x' : P'.Sheets),
    (∀ a, σ (x.val a) = x'.val a) → f * P.mark x = P'.mark x' * e

section
variable (A)

open PowerSeries in
structure TransportLaws (Z : Type u) [Fintype Z] [DecidableEq Z] : Prop where
  sheetTransport_shift (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) (e : Perm Z) :
    sheetTransport p q D (w.shift e) = e.pmat ℂ * sheetTransport p q D w
  sheetTransport_band (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) (j : Fin D) :
    (sheetTransport p q D w).submatrix id (Prod.mk j) ∈ Band p w
  analytic_sheetTransport (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
      {z : ℂ} (hz : segment ℝ w.z z ⊆ Base L) :
    AnalyticAt ℂ (fun t => sheetTransport p q D (w.move t)) z
  principal (p : Point A Z) (q : ℂ) (D : ℕ)
      (i : Z) (j : Fin D × Z) (n : ℕ) (hn : n < 2*D) :
    coeff n (taylorSeries 0 (fun t => sheetTransport p q D (p.move (p.z+t)) i j -
      if i = j.2 then (p.z+t-q)^j.1.val else 0)) = 0
  jet (p q : Point A Z) (D : ℕ) (i j : Fin D × Z) :
    coeff i.1.val (taylorSeries 0 (fun t => sheetTransport p q.z D (q.move (q.z+t)) i.2 j)) =
      exactTransport p q D i j
  analytic_exactTransport (p q : Point A Z) (D : ℕ)
      {z : ℂ} (hz : segment ℝ q.z z ⊆ Base L) :
    AnalyticAt ℂ (fun t => exactTransport p (q.move t) D) z
  exactTransport_band (p q : Point A Z) (D : ℕ) (i j : Fin D) :
    (exactTransport p q D).submatrix (Prod.mk i) (Prod.mk j) ∈ Band p q
  trip_band (P Q : Vertex A Z) (D M : ℕ) (i j : Fin D) (s : ℂ) :
    ((trip P Q D M).map (Polynomial.eval s)).submatrix (Prod.mk i) (Prod.mk j) ∈
      Band P.toPoint Q.toPoint

/-- Estimates on compact cores. H is depth for step endpoints;
J (possibly much bigger) for evaluating sheetTransport. Constants very loose.
All bounds independently of register size. -/
structure TransportBounds (H J B : ℝ) (Z : Type u) [Fintype Z] [DecidableEq Z] : Prop where
  norm_sheetTransport (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
      (hp : Core L H p.z) (hq : ‖q‖ ≤ Real.exp H) (hw : Core L J w.z) :
    ‖sheetTransport p q D w‖ ≤ Real.exp (B + 1000*H*D) * max 1 (dist w.z p.z ^ (2*D))
  norm_exactTransport (p q : Point A Z) (D : ℕ)
      (hp : Core L H p.z) (hq : Core L H q.z) :
    ‖exactTransport p q D‖ ≤ Real.exp (B + 1000*H*D)
  short (p q : Point A Z) (D : ℕ) (hp : Core L H p.z)
      (hq : dist q.z p.z ≤ Real.exp (-1000*H)) (he : p.move q.z = q) :
    ‖exactTransport p q D - 1‖ ≤ Real.exp (B - H*D)
  arc (P Q : Vertex A Z) (D M : ℕ)
      (hp : Core L H P.z) (hq : Core L H Q.z)
      (hp' : ‖P.slope‖ ≤ Real.exp H) (hq' : ‖Q.slope‖ ≤ Real.exp H)
      (S : ℝ) (hS : 10*H ≤ S) (s : ℂ) (hs : ‖s‖ ≤ Real.exp (-S)) :
    ‖(trip P Q D M).map (Polynomial.eval s) - exactTransport (P.atZ s) (Q.atZ s) D‖ ≤
      Real.exp (B + 1000*H*D + (5*H-S)*(M+1))
end

structure TransportEstimates : Prop where
  laws {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L} (hA : 0 < A.deg)
    {Z : Type u} [Fintype Z] [DecidableEq Z] : TransportLaws A Z
  bounds {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L} (hA : 0 < A.deg)
    (H J : ℝ) (hH : 1 ≤ H) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (Z : Type u) [Fintype Z] [DecidableEq Z], TransportBounds A H J B Z

open Places

structure HeightEstimates : Prop where
  mirror {L : Line ℚ} {A : Cover L} (hA : 0 < A.deg)
      {Z : Type u} [Fintype Z] [DecidableEq Z]
      {σ : Arch} {e f g : Perm Z}
      {P P' Q Q' : Vertex A Z}
      (hp : Vertex.Mirror σ e f P P') (hq : Vertex.Mirror σ e g Q Q')
      (D M : ℕ) :
    Matrix.reindex (Equiv.prodCongr (.refl _) g) (Equiv.prodCongr (.refl _) f)
      ((trip P Q D M).map (Polynomial.map σ.toAlgHom.toRingHom)) =
        trip P' Q' D M
  height (L : Line ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Cover L) (_hA : 0 < A.deg),
      ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g : ℕ) (_hg : A.SplittingBudget g)
        (μ : Law) (H : ℝ)
        (Z : Type u) [Fintype Z] [DecidableEq Z]
        (P Q : Vertex A Z) (_ : μ.h P.z ≤ H) (_ : μ.h P.slope ≤ H)
        (_ : μ.h Q.z ≤ H) (_ : μ.h Q.slope ≤ H)
        (D M : ℕ),
        MatrixHeight.MeanPolyBound μ M ((B + C*(D+M)) * (1 + H + Real.log g)) (trip P Q D M)

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
