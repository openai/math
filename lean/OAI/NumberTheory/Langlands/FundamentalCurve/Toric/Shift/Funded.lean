module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift

/-!
# Shift-invoice interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R] {ι : Type} {W Q Z : Reg R} {v : R.Place} {T : ℝ}

namespace Shift
open Link BS
variable (d : Shift ι A W)
variable {rel : ι → ι → Prop} [Fintype ι] [Nonempty ι]
  {w : Wheel ι Z} {S : Cell rel A} {a ε : ℝ}

def ink (i : ι) : BS (A ⊗ᵣ W) := (0 ⊗ₛ ind d.x).mv (d.sh i)

def invoice (w : Wheel ι Z) (v : R.Place) (T : ℝ)
    (D : Device R rel) (X : Fleet rel A) (Y : Fleet rel B) (s : ℝ) :=
  let arm := (0 : Fleet rel Z).tensor (X.tensor (0 : Fleet rel W))
  ((D.put (Y.tensor arm)).scale s +
    (0 ⊗ₛ 0 ⊗ₛ w.steer d.ink)).tax v T

def Eligible (w : Wheel ι Z) (v : R.Place) (T : ℝ)
    (S : Cell rel A) (a ε : ℝ)
    (D : Device R rel) (l u : ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → l ≤ r * S.lo → r * S.hi ≤ u →
    ∀ {B : Reg R} (Y : Fleet rel B), Y.Box u →
      d.invoice w v T D (S.x.scale r) Y (a/r) ≤ ε

structure Funded (w : Wheel ι Z) (v : R.Place) (T : ℝ)
    (S : Cell rel A) (a ε : ℝ) : Prop where
  nonneg : 0 ≤ a
  fixes i j : ((S.x j) ⊗ₛ 0).mv (d.sh i) = S.x j ⊗ₛ 0
  eligible : ∀ l u, 0 < l → l ≤ u → ∃ D, d.Eligible w v T S a ε D l u

variable {d}

def Funded.bank (h : d.Funded w v T S a ε) : Bank R rel :=
  ⟨_, h.eligible⟩

end Shift
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
