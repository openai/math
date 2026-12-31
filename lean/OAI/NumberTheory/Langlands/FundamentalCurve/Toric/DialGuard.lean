module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink

/-!
# Stopping API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

namespace Dial
variable (d : Dial T G U W)

def tug (F : BS W) (p : Leaf T A X) (t : A → G) (Q : BS X) :=
  (Q ⊗ₛ F).mv (d.lever p t)

def pitch (F : BS W) (p : Leaf T A X) (t : A → G) :=
  ((0 : BS X) ⊗ₛ F).call (d.tug F p t 0)

/-- Invariant in stopping procedure. The comparison is to the starting
signal under arbitrary future shifts, not just the previous one. -/
def Guard (i : Ink T) (F H : BS W) (a : ℝ) :=
  ∀ {S L : Type} [Finite S] [Nonempty S] [Finite L] [Nonempty L]
    {M} (p : Leaf T S M) {g : S → L}, Fair g → ∀ (t : L → G) (Q : BS M),
      (Q ⊗ₛ F).d (d.tug H p (fun x => t (g x)) Q) ≤ a + 2 * i.err p g Q

def Stopped (i : Ink T) (F : BS W) (ε : ℝ) :=
  d.Guard i F F ε

end Dial

/-- Unit bounded signal of cheap type. -/
structure BS.Signal (F : BS X) : Prop extends F.Clean where
  cap : F.Capped 1

namespace Dial
variable (d : Dial T G U W)

structure Kept (F : BS W) (p : Leaf T A X) (H : BS (X ⊗ᵣ W)) (b : ℝ) : Prop where
  signal : H.Signal
  close : H.d (0 ⊗ₛ F) ≤ b
  pitch {B : Type} {Y : Reg R} (q : Leaf T B Y) (t : B → G) (r) :
    (d.pad p).pitch H q t r ≤ d.pitch F q t r

end Dial

def Stopping (i : Ink T) :=
  ∀ {G U} [CommGroup G] {W} (d : Dial T G U W) {J : Type} [Fintype J]
    (F : J → BS W) {a b ε : ℝ}, a < b → 0 < ε →
    (∀ j, (F j).Signal) → (∀ j, d.Stopped i (F j) a) →
    ∃ (A : Type) (X : Reg R) (p : Leaf T A X) (H : J → BS (X ⊗ᵣ W)), ∀ j,
      d.Kept (F j) p (H j) b ∧ (d.pad p).Stopped i (H j) ε
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
