module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AdmitAPI

/-!
# Supporting a one-active cell against all tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
open Link

namespace BS

/-- Widen on the right (still to left of cell register A). -/
def pad (F : BS (B ⊗ᵣ A)) (C : Reg R) : BS ((B ⊗ᵣ C) ⊗ᵣ A) :=
  (F.widen C).mv ((braid C B).after A)

/-- Distance when using independent spectators. Not necessarily zero on diagonal. -/
def apart (F : BS (B ⊗ᵣ A)) (G : BS (C ⊗ᵣ A)) :=
  (F.pad C).d (G.widen B)

/-- External concatenation for two cells. -/
def zip (F : BS (C ⊗ᵣ A)) (G : BS (D ⊗ᵣ B)) :
    BS ((C ⊗ᵣ D) ⊗ᵣ A ⊗ᵣ B) :=
  (F ⊗ₛ G).mv (weave ..)

end BS

/-- Approximate projection certificate. With exact minimizers, take `H = F` a
minimum-norm point in the convex region, independent-spectator distance zero
between copies. Paying for tentative projection avoids accumulation of error
across many small-weight copies. -/
structure Support (p : Bank R rel) (S : Cell rel A)
    (F : BS (B ⊗ᵣ A)) (v : ℝ) : Prop where
  mean : F.mean = 0
  project {E : Reg R} {G : BS (E ⊗ᵣ A)} : Admit p S G →
    ∀ ε > (0:ℝ), ∃ (W : Reg R) (H : BS (W ⊗ᵣ A)),
      H.mean = 0 ∧ F.apart H ^ 2 + H.apart G ^ 2 ≤ G.sq - v + ε

def Lower (p : Bank R rel) (S : Cell rel A) (v : ℝ) : Prop :=
  ∀ ⦃E : Reg R⦄ ⦃G : BS (E ⊗ᵣ A)⦄, Admit p S G → v ≤ G.sq
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
