module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Cube
public import OAI.NumberTheory.Langlands.RecordingScript
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Width obstruction: inputs, degree book and records

Auxiliary to the pin argument. An extraction has common statistics (`Tally`) at all corners
of a cube. At each corner, record the answer as layer of a filtration (`Reader`). This layer
feels its own address in the book: the corresponding affine family of degrees exhibits a
positive response in the corner direction.

Numerical parameters (`Params`):
* `H`: primary budget;
* `S`: secondary cutoff for negative tail;
* `K`: repetitions of each row;
* `R`: number of rows;
* `δ`: single-coordinate sensitivity factor.

Around the base degree, the variations are small in two senses: ℓ¹, and coordinate-by-coordinate
(even smaller). The budget controlling these depends on current length plus positive-vs-negative
degree (package using a suitable subobject). See `Book.Valid`.

All book/reader conditions use a function `r : C → ℝ`, length in the passive category, that
will be identified with length after realization. Write degrees directly in their centered
form (so base degrees sum to zero on any page).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open Recording

structure Params where
  H : ℝ
  S : ℝ
  K : ℝ
  R : ℝ
  δ : ℝ

namespace Params

structure Valid (q : Params) : Prop where
  hH : 16 ≤ q.H
  hS : q.H ≤ q.S
  hK : 1 ≤ q.K
  k_le : q.K ≤ q.R
  s_le : q.S ≤ q.R
  large : q.H ^ 32 * √q.K ≤ q.R
  δ_pos : 0 < q.δ

def Tiny (q : Params) (n : ℕ) : Prop :=
  q.δ * (1 + Real.log (n + 1 : ℝ)) * q.R ^ 512 ≤ 1

end Params

structure Book (M : Ac.{0}) (J L : Type) where
  base : M → ℝ
  z : L → J → M → ℝ

variable {C M : Ac.{0}} [Tensor C] (W : Backstage C M) (r : C → ℝ)
variable {J L : Type} [Fintype J]

namespace Book

variable (B : Book M J L)

def increment (l : L) (x : J → ℝ) (Y : M) : ℝ :=
  ∑ i, x i * B.z l i Y

def deg (l : L) (x : J → ℝ) (Y : M) : ℝ :=
  B.base Y + B.increment l x Y

end Book

variable [Abel M]

/-- Additive invariant. -/
def IsAdditive (d : M → ℝ) : Prop :=
  ∀ ⦃X Y Z : M⦄ ⦃i : Mor X Y⦄ ⦃p : Mor Y Z⦄, ShortExactA i p → d Y = d X + d Z

structure Functional (d : M → ℝ) : Prop where
  add : IsAdditive d
  scale (X : C) (Y : M) : d (W.act X Y) = r X * d Y

/-- Upper bound H on subobjects, lower bound -S on quotients. -/
structure Between (w d : M → ℝ) (H S : ℝ) (Y : M) : Prop where
  upper (U : Sb Y) : d U.obj ≤ H * w U.obj
  lower (U : Sb Y) : -(S * w U.quot) ≤ d U.quot

structure TailBound (w d : M → ℝ) (H S v : ℝ) (Y : M) : Prop
    extends Between w d H S Y where
  tail (U : Sb Y) : -(H * w U.quot) - v / S * w Y ≤ d U.quot

structure Book.Valid (B : Book M J L) (W : Backstage C M) (r : C → ℝ) (H δ : ℝ) : Prop where
  base : Functional W r B.base
  z (l : L) (i : J) : Functional W r (B.z l i)
  grad (l : L) (x : J → ℝ) (hx : InCube x) (Y : M) :
    ∃ U : Sb Y,
      let budget := H * r (W.see Y) + B.deg l x U.obj - B.deg l x U.quot
      (∑ i, |B.z l i Y|) ≤ budget ∧ ∀ i, |B.z l i Y| ≤ δ * budget

def Book.Light (B : Book M J L) (W : Backstage C M) (r : C → ℝ) (H S v : ℝ) (Y : M) : Prop :=
  ∀ l x, InCube x → ∀ X : C, TailBound (fun Z => r (W.see Z)) (B.deg l x) H S v (W.act X Y)

structure Tally (L : Type) where
  /-- Probability. -/
  p : L → ℝ
  /-- Mean. -/
  μ : L → ℝ
  /-- Response. -/
  a : L → ℝ
  /-- Tail budget. -/
  v : L → ℝ

namespace Tally

variable [Fintype L]

structure Fits (t : Tally L) (q : Params) : Prop where
  a_nonneg (l : L) : 0 ≤ t.a l
  v_nonneg (l : L) : 0 ≤ t.v l
  center : ∑ l, t.p l * t.μ l = 0
  cost : ∑ l, t.p l * t.v l ≤ q.H ^ 2
  signal : q.H ^ 32 ≤ (∑ l, t.p l * t.a l) * √q.K

end Tally

/-- One page per corner, each on the tensor product of the corner-dependent left object
and a common right object. -/
abbrev Reader (W : Backstage C M) (J L : Type) := Script W (J → Bool) L

namespace Reader

variable {W} [Finite L] [LinearOrder L]

structure Valid (P : Reader W J L) (r : C → ℝ) (B : Book M J L) (t : Tally L) (H S : ℝ) :
    Prop where
  ready : P.Ready
  pos (ξ) : 0 < r (W.see (W.act (P.left ξ) P.right))
  rank (ξ l) :
    r (W.see ((P.page ξ).obj l)) = t.p l * r (W.see (W.act (P.left ξ) P.right))
  mean (ξ l) : B.base ((P.page ξ).obj l) = t.μ l * r (W.see ((P.page ξ).obj l))
  response (ξ l) :
    B.increment l (corner ξ) ((P.page ξ).obj l) = t.a l * r (W.see ((P.page ξ).obj l))
  light (ξ l) : B.Light W r H S (t.v l) ((P.page ξ).obj l)

end Reader

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
