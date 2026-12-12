module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FieldTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RegionOp


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates Filter
open scoped UpperHalfPlane MatrixGroups Alphabet

def stretch (u v : ℕ) : Region := ⟨-(u:ℤ),v,by omega⟩

section
variable [Digit]

def Reed (P : ℕ) : Prop := ∃ i : ℕ, P = Digit.val ^ i

structure Range (P : ℕ) (l : Level) (u v : ℕ) : Prop where
  powered : Lamp.Powered l
  reed : Reed P
  low : P * l.M = Digit.val ^ u
  high : l.N = P * Digit.val ^ v

/-- Label identification (using wires Unit × Bool). -/
structure DigitCoordinates (P : ℕ) (l : Level) (J : Region)
    (e : Labels (J.all Duo) ≃ l.S) : Prop where
  xy (x i) : l.spos P (e x) i = x.xy ((),i)
  op (γ : SL(2,ℤ)) (x) : LPerm _ γ (e x) = e (J.op (scene Unit γ) x)
  query (τ : ℍ) (x) : l.query P τ (e x) = ask (pairQ τ) x
  step [Alphabet l.S] (A : Arena) :
    run e ((J.all Duo).step A .unit 0) = A.read (l.coarse P) 1

end

class Pipes : Prop where
  pitch [Digit] {k : ℝ} (h : 1 ≤ k) :
    ∃ P, Reed P ∧ RadixGauge Digit.val k P
  notes [Digit] {P : ℕ} {l : Level} (rd : Reed P) (dvd : P ∣ l.N) (pw : Lamp.Powered l) :
    ∃ u v, Range P l u v
  chord [Digit] {P : ℕ} {l : Level} {u v} (h : Range P l u v) :
    P ∣ l.N ∧
    (l.N / P = P * l.M ↔ u = v) ∧
    ∃ e, DigitCoordinates P l (stretch u v) e
  reach [Digit] (hf : Digit.val = 2 ∨ Digit.val = 5) {P : ℕ} (rd : Reed P) :
    ∀ᶠ u in atTop, ∀ v, ∃ l, Range P l u v
  grow [Digit] (P G : ℕ) :
    ∀ᶠ n in atTop, ∀ l, Range P l n n → G ≤ l.N ∧ G ≤ l.M
  spread [Digit] (G : ℕ) :
    ∃ G' : ℕ, ∀ P l u v, Range P l u v → G' ≤ l.M → G ≤ u

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon
