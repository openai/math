module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Letter

/-!
# Tape-to-atlas service interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections

variable {A : Arith} [A.Full] {P : PrimePlaces A} {t : Terrain} {L : ℝ} {T : ETape P L}

namespace Letter
variable (x y : Letter t T)

structure Size (ρ : ℝ) : Prop where
  dry (i) : rk (x.g i) = ρ
  wet (i s j) : rk (x.l i s j) = ρ

def Fixed : Prop := ∃ ρ, x.Size ρ ∧ x.Backed ρ

def Dry : Prop := ∀ i, IsCompl (x.g i) (y.g i)

def Wet : Prop := ∀ i s j, IsCompl (x.l i s j) (y.l i s j)

/-- Backed letter with a backed complement (dry). -/
def Noble : Prop := x.Fixed ∧ ∃ y : Letter t T, y.Fixed ∧ x.Dry y

structure Mobile : Prop where
  size : ∃ ρ, x.Size ρ
  travels : x.Travels
  bill : x.Bill

def Weak : Prop := x.Noble ∨ x.Mobile ∧ ∃ y : Letter t T, y.Noble ∧ x.Dry y

structure Posts : Prop where
  mobile : x.Mobile
  currents : x.Currents
  moves : x.Moves
  period (i s j) : x.l i s (j+t.N) = x.l i s j
  noble : y.Noble
  dry : x.Dry y
  wet : x.Wet y

def Splits (z : Letter t T) (p : t.good) (n : ℤ) : Prop :=
  ∀ i s, s.p = p →
    z.l i s 0 ⊓ x.l i s n ⊔ z.l i s 0 ⊓ y.l i s n = z.l i s 0

/-- These letter configurations can enter the warmup. -/
structure Service (a : Atlas T (dry (t := t) T)) : Prop where
  top : a.LitUp ⊤
  bot : a.LitUp ⊥
  lit {x : Letter t T} : x.Noble → a.LitUp x.g
  weak {x : Letter t T} : x.Weak → a.Weak x.g
  sharp {x y : Letter t T} : x.Posts y → a.Sharp x.g
  splits {x y z : Letter t T} {p n} : x.Posts y → z.Weak → x.Splits y z p n →
    a.Splits p n x.g y.g z.g

end Letter

class ServiceAPI : Prop where
  service {A : Arith} [A.Full] {P : PrimePlaces A} {L : ℝ} {T : ETape P L}
    (t : Terrain) : T.Valid → T.mult = 1 →
      ∃ a : Atlas T (dry (t := t) T), Letter.Service a

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
