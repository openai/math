module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height

/-!
# Analytic variation of trajectory matrices

Entry property through subrings, e.g. uniform-approximation properties
by analytic functions of a disk variable in applications in P5.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

variable {p : Nat.Primes} {Z : Type}
  (r : Subring (Z → FrameC p))

structure UniformRing : Prop where
  const (x) : (fun _ => x) ∈ r
  turn {x} (hx : x ∈ r) (k) : (fun z => Coil.turn p k (x z)) ∈ r
  closed (x) (h : ∀ d : ℝ, ∃ y ∈ r, ∀ z, x z - y z ∈ Fr.ideal p d) : x ∈ r

/-- Entry regularity with constant reduction. -/
structure Regular {ι : Type} [Fintype ι] [DecidableEq ι] (g : Z → Fr p ι) : Prop where
  val (i j) : (fun z => (g z).val i j) ∈ r
  inv (i j) : (fun z => ((g z)⁻¹).val i j) ∈ r
  red (z z') : Matrix.GeneralLinearGroup.map (Witt.Frame.red _ _) (g z) =
    Matrix.GeneralLinearGroup.map (Witt.Frame.red _ _) (g z')

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope p}

structure Family {a s} (X : Z → l.Plate a s) : Prop where
  const (z z') : (X z).h = (X z').h
  shallow : ∃ t > 0, ∀ z, (X z).Shallow t
  tag (i) : (fun z => ((X z).z i).val) ∈ r
  vertex (i e) : Regular r (fun z => (X z).vertex i e)
  aux (i) : Regular r (fun z => (X z).aux i)

/-- Analytic variation property. -/
def FamilyLaw (l : S.Scope p) : Prop :=
  ∀ {Z : Type} {r : Subring (Z → FrameC p)}, UniformRing r →
    ∀ {a s} {X : Z → l.Plate a s}, Family r X → ∀ d b j,
      let T := fun z => (X z).path d b j
      (∀ z z', (T z).Λ = (T z').Λ) ∧
      StepOn (fun u z => (T z).M u) (Digit.slit p) ∧
      ∀ u, Regular r (fun z => (T z).M u)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
