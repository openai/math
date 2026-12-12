module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Bounds

/-!
# Volume-cost criterion

A volume criterion for the cost of translated tensor products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open MeasureTheory Finset
open scoped RealInnerProductSpace Classical

open Filter

variable {E K X J : Type}

/-- Exponentially good in *relative Frobenius norm*, optionally
also allowing a highly divisible remainder. -/
def Tight [RCLike K] (m : Mode) (r : ℝ) (h : ℕ) (x z : X → K) : Prop :=
  ∃ l, fro l ≤ fro x * 2^(-r) ∧
  match m with
  | none => x - z = l
  | some d => (∀ i, Grid d (-(h:ℤ)) (l i)) ∧
              ∀ i, Grid d ⌈r⌉ ((x - z - l) i)

abbrev Tiles (b : Bundle E) (J : Type) (t : ℕ) :=
  J → Fin t → b.Index

def stack [Add E] (b : Bundle E) (at_ : J → E) (t : ℕ) :
    Layout E (Tiles b J t) :=
  Layout.pi fun j => (b.layout.map (at_ j + ·)).pow t

def stackY (K : Type) [Field K] (b : Bundle E) (J : Type) [Fintype J] (t : ℕ) :
    Tiles b J t → K :=
  tpi fun _ => tpow (b.Y K) t

/-- Achievable price per tile (uniform bound over globally short
placements). Here we think of stacking tiles at finitely many
translation offsets. For each finite choice of offsets and all
sufficiently many parallel copies we must serve an approximation
within the price budget.

The overall precision should be proportional to the total number
of tiles used, with constant independent of the offsets and their number. -/
def VolPrice (K : Type) [RCLike K] [NormedAddCommGroup E] (b : Bundle E) (c : ℝ) : Prop :=
  ∃ (m : Mode) (_ : Valid m) (σ : ℝ) (_ : 0 < σ) (B : ℕ),
    ∀ (J : Type) [Fintype J] [Nonempty J] (o : J → E),
      ∀ᶠ t : ℕ in atTop,
        let n := Fintype.card J * t
        ∃ z, Tight m (σ*n) (B*n) (stackY K b J t) z ∧
          ∀ (p : Price K E), (∀ x y, p.d x y ≤ dist x y) →
            Fits p (tensorObj (stack b o t) z) (c*n)

class VolumeBound : Prop where
  floor (K E : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (flat : AdmitsRationalPrice E) (b : Bundle E) (c : ℝ) (hc : 0 ≤ c) :
    VolPrice K b c → b.charge W ≤ c

end OAI.NumberTheory.Transcendence.TensorRate.Copy
