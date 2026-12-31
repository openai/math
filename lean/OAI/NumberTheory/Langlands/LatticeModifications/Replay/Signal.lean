module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stage

/-! # Replay: packaged signals along sweeps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

/-- An allowed-sign set (true means negative). -/
structure Choir (J : Type) where
  ok : (J → Bool) → Prop
  const (b) : ok (fun _ => b)
  add {a b} : ok a → ok b → ok (fun j => a j ^^ b j)
  sep {j k : J} : (∀ a, ok a → a j = a k) → j = k

def Choir.full (J : Type) : Choir J where
  ok _ := True
  const _ := trivial
  add _ _ := trivial
  sep {j k} h := by
    classical
    simpa using h (fun i => decide (i = k)) trivial

def Pack.sign {C : TriCat.{0}} {J : Type} [Fintype J] {X : C} (p : Pack X J)
    (a : J → Bool) : X ⟶ X :=
  ∑ j, if a j then -(p.proj j ≫ p.incl j) else p.proj j ≫ p.incl j

structure Parcel (R : Route) (i : ℕ) (X : (R.X i).Act) where
  J : Type
  [fin : Fintype J]
  p : Pack X J
  addr : J → R.Addr
  signs : Choir J

attribute [instance] Parcel.fin

abbrev Route.Q (R : Route) (i : ℕ) := (R.X i).P I

variable {R : Route} {i : ℕ} {X : (R.X i).Act}

def score (s : Show R) (t : ℕ) (x : Parcel R i X) : ℝ :=
  ∑ j, s.read t i (x.addr j) (x.p.obj j)

structure Hot (s : Show R) (t : ℕ) (a b ε : ℝ) (x : Parcel R i X) : Prop where
  live (j) : R.live i (x.addr j)
  phase : (R.Q i).Icc (s.φ t - ε) (s.φ t + ε) X
  mass : (R.Q i).mass X ≤ a + ε
  value : b - ε ≤ score s t x
  deficit : (R.Q i).mass X - score s t x ≤ ε

def Small (ε : ℝ) : Prop := 0 < ε ∧ ε ≤ 1/65536

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
