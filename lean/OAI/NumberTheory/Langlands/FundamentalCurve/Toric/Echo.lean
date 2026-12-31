module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift.Funded
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Season
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime

/-!
# Echo guarantee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R]

def Link.reps (e : Link A A) : ℕ → Link A A
  | 0 => Link.refl _
  | n+1 => reps e n ≫ᵢ e

namespace Chime
variable {ι : Type} {rel : ι → ι → Prop} {N : ℕ}

def delta (x : Chime R rel N) (i j : Fin N) :=
  x.go i ≫ᵢ (x.go j).symm

end Chime

/-- A good, funded chime yields a pair of different endpoints giving low
cost for *all* targets witnessable for powers of the corresponding delta. -/
def Echo (R : Arith) [Coherent R] [NeutralTensor R] : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] {rel : ι → ι → Prop} {N P : ℕ}
    {rep : ι → Fin N → Fin N} {x : Chime R rel N}
    {Z W : Reg R} {d : Shift ι x.a W} {w : Wheel ι Z}
    {v : R.Place} [v.canSpec.Good] {T a ε : ℝ},
    w.Season v T → Chime.Size P rep → x.Good P rep → x.time = 1 →
    d.Funded w v T x.cell a ε →
    ∃ i j : Fin N, i ≠ j ∧
      ∀ (n : ℕ) (target : ι → (x.z ⊗ᵣ W).Cut) (δ : ℝ),
        d.Witness ((x.delta i j).reps n) target δ →
          w.cost v T (fun s => BS.ind (target s)) ≤
            ε + (n * (a / (P:ℝ)^4) + δ)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
