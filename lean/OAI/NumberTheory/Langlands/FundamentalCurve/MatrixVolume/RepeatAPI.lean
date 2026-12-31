module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.VolumeAPI

/-!
# Exact volume formula after full repetition of each vertex

Intended for exact passive pair calculations in variation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix

variable {n : ℕ} {ι : Type}

/-- Repeat every row-column r times. -/
def repeated (r : ℕ) (D : Sq n ι) : Sq n (ι × Fin r) :=
  D.submatrix Prod.fst Prod.fst

/-- Column vector as block matrix. -/
def col (x : ι → Mat n) : Rect n ι Unit := of fun i _ => x i

def quad [Fintype ι] (D : Sq n ι) (x : ι → Mat n) : ℝ :=
  theta (((col x)ᴴ * D * col x) () ())

variable (A : StarSubalgebra ℝ (Mat n)) (a : ℝ) (V : Volume n) (r : ℕ)

structure Repetition : Prop where
  volume {ι : Type} [Fintype ι] {D : Sq n ι} (h : Herm A D) (hp : Pos D) :
    V.v (repeated r D) = (r.factorial : ℝ) ^ Fintype.card ι *
      determinant D ^ (a / n)
  probe {ι : Type} [Fintype ι] {D : Sq n ι} (h : Herm A D) (hp : Pos D)
    {x : ι → Mat n} (hx : ∀ i, x i ∈ A) (t : ℝ) :
    V.v (augment a (repeated r D) (fun i => x i.1) t) =
      max (t - a * quad (inverse D) x) 0 * V.v (repeated r D)

class RepetitionTheorem : Prop where
  result {n : ℕ} {A : StarSubalgebra ℝ (Mat n)} {a : ℝ} {V : Volume n} {r : ℕ} :
    Laws A a V → a = r → Repetition A a V r

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
