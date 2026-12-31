module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Shade

/-!
# Scalar tubes

A tube through a `Flare` centered on a chosen root is a path of roots, with
harmonic depth data, on an open set obeying the collar principle at the center.
Here we record the tube existence assertion for subsequent verification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open BLine ArithmeticIntersections Mixed

variable {p : Nat.Primes} {Λ : Type}

/-- Depth collar maximum principle at zero. -/
def Collar (U : Set (Paper p)) (s : Ground p → ℝ) (a b : ℝ) : Prop :=
  ∀ ⦃f u v⦄, WPSHOn U f → a < u → v < b →
    (∀ z, pt z ∈ U → s z ≤ u ∨ v ≤ s z → f z ≤ 0) → f 0 ≤ 0

structure Node (p : Nat.Primes) where
  x : Cp p
  lift : AinfC p

structure Node.OK (C : Crown p Λ) (n : Node p) : Prop where
  center : C.At n.x
  root : IsRoot n.lift
  theta : Disk.theta p n.lift = n.x

structure Tube (C : Crown p Λ) (a b : ℝ) (U : Set (Paper p)) (n : Ground p → Node p) :
    Prop where
  isOpen : IsOpen U
  zero : pt 0 ∈ U
  inside (z) : pt z ∈ U → ‖z‖ < 1
  node (z) : pt z ∈ U → (n z).OK C
  path : Path U (fun z => (n z).lift)
  harm (i) : HarmOn U (fun z => C.depths (n z).x i)
  span (z) : pt z ∈ U → C.span (n z).x ∈ Set.Ioo a b
  collar : Collar U (fun z => C.span (n z).x) a b

structure Tubes (C : Crown p Λ) : Prop where
  flares {a x} : 0 < a → C.At x → ∃ F, Flare C a x F
  lift {a b} {w : Node p} {F} :
    w.OK C → 0 < a → C.span w.x ∈ Set.Ioo a b →
      Flare C a w.x F →
        ∃ U n, Tube C a b U n ∧ n 0 = w ∧ ∀ z, (n z).x = F.eval z.sharp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
