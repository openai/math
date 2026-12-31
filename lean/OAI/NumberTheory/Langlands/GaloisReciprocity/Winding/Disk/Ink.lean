module

public import OAI.NumberTheory.Langlands.BLine.Harm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root
public import OAI.ArithmeticGeometry.Langlands.TeichCp
public import OAI.NumberTheory.Langlands.BTProduct
public import OAI.NumberTheory.Langlands.PrimeFact

/-!
# Jensen interface for disks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Mixed BLine

abbrev Ground (p : Nat.Primes) := Tilt p (Cp p)
abbrev Paper (p : Nat.Primes) := BLine (Ground p)

variable {p : Nat.Primes}

def theta (p : Nat.Primes) : AinfC p →+* Cp p :=
  (unitBall (Cp p)).subtype.comp (Ainf.theta p (Cp p))

/-- A path of small roots, by adding fixed roots and uniformly small monomials. -/
inductive Path (U : Set (Paper p)) : (Ground p → AinfC p) → Prop
  | const {y} (hy : IsRoot y) : Path U (fun _ => y)
  | monomial (c : Ground p) (n : ℕ)
      (h : ∃ r < 1, ∀ z, pt z ∈ U → ‖c * z^n‖ ≤ r) :
      Path U (fun z => cpTeich (c * z^n))
  | add {x y} : Path U x → Path U y → Path U (fun z => x z + y z)

/-- Allowed Jensen inputs. -/
abbrev Ink (p : Nat.Primes) (X : Type) :=
  Set (Paper p) → (Ground p → X) → Prop

variable {X : Type} [Lattice X] [Ranked X] [BT X]
         {Y : Type} [Lattice Y] [Ranked Y] [BT Y]
         {Z : Type} [Lattice Z] [Ranked Z] [BT Z]

def Draws (I : Ink p X) (R : AinfC p → ℝ → X) : Prop :=
  ∀ ⦃U y h a⦄, IsOpen U → Path U y → HarmOn U h →
    (∀ z, pt z ∈ U → h z ∈ Set.Icc 0 a) → I U (fun z => R (y z) (h z))

structure InkOK (I : Ink p X) : Prop where
  const {U} (x) : IsOpen U → I U (fun _ => x)
  shift {U f} (a : ℝ) : IsOpen U → I U f → I U (fun z => shift (f z) a)
  sup {U f g} : IsOpen U → I U f → I U g → I U (fun z => f z ⊔ g z)
  rank {U f} : IsOpen U → I U f → WPSHOn U (fun z => rk (f z))

structure Partner (P : BT.Product X Y Z) (I : Ink p X) (J : Ink p Y) : Prop where
  const {U} (y) : IsOpen U → J U (fun _ => y)
  gap {U f g h} (z : Z) : IsOpen U → I U f → J U g → HarmOn U h →
    WPSHOn U (fun s => gap (P.mul (f s) (g s)) (shift z (h s)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
