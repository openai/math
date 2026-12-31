module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AdmitAPI

/-!
# Movement required at shot ends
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

/-- Link with no shot additive. -/
def ending {Z : Reg R} (e : Link (A ⊗ᵣ Z) (A ⊗ᵣ Z)) : Shot A Z := ⟨0, e⟩

namespace Link

abbrev On (A Z : Reg R) := Link (A ⊗ᵣ Z) (A ⊗ᵣ Z)

variable {Z W : Reg R}

def zip (e : On A Z) (f : On B W) : On (A ⊗ᵣ B) (Z ⊗ᵣ W) :=
  weave .. ≫ᵢ (e ⊗ᵢ f) ≫ᵢ weave ..

/-- Two ends can be swapped by pre-action on the probe and a common post-action. -/
def Swap (e f : On A Z) : Prop :=
  ∃ (r : Link Z Z) (d : On A Z),
    e ≫ᵢ d = r.before A ≫ᵢ f ∧ f ≫ᵢ d = r.before A ≫ᵢ e

end Link
open Link

def Escape (p : Bank R rel) (S : Cell rel A) {Z : Reg R} (e f : On A Z)
    (u : ℝ) : Prop :=
  0 < u → ∀ {E : Reg R} {F : BS (E ⊗ᵣ A)}, Admit p S F →
    u < ((ending e).see F).d ((ending f).see F) ^ 2

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
