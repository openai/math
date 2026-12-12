module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Branch
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Lens
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Varying systems

A `View` gives a principal open and an arithmetic group.
`View.Pan` systems include slots for that group and for Hodge tori along paths.
We specialize (to lenses) and axiomatize pure variations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Curves Groups Arith.Local Matrix
open scoped ComplexOrder

variable {r : ℕ}

abbrev DOpen (f : MvPolynomial (Fin r) ℂ) : Set (Fin r → ℂ) :=
  {x | f.eval x ≠ 0}

/-- The base for varying systems. -/
structure View (f : MvPolynomial (Fin r) ℂ) (a : DOpen f) where
  Γ : Type 1
  [groupΓ : Group Γ]
  [topΓ : TopologicalSpace Γ]
  loop : πpath a a → Γ

namespace View

attribute [instance] groupΓ topΓ

variable {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} (V : View f a)


inductive Port where
  | hod (x : DOpen f) (γ : πpath a x) (t : HT)
  | et (p : Nat.Primes) (g : V.Γ)

/-- Varying system. -/
abbrev Pan := RSys ⊤ V.Port

variable {V} {R : Type} [CommRing R] {s : R →+* ℂ}
variable {n : Type} [DecidableEq n] [Fintype n]

def port {x : DOpen f} (γ : πpath a x) (d : GalAt s → V.Γ) :
    LI s → V.Port
  | .hod t => .hod x γ t
  | .et p g => .et p (d g)

/-- Specialization along a path and decomposition map. -/
def specialize (X : V.Pan n) {x : DOpen f} (γ : πpath a x)
    (d : GalAt s → V.Γ) : Lens s n :=
  X.restrict ⊤ (port γ d)

local instance vpFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

def ContinuousEt (X : V.Pan n) : Prop :=
  ∀ p : Nat.Primes, ∃ ρ : V.Γ →* GL n ℚ_[p], Continuous ρ ∧
    ∀ g, GeneralLinearGroup.map (stdEmb p) (ρ g) = X.T (.et p g)

/-- Tate(-w). -/
def line (w : ℤ) : RSys ⊤ HT Unit where
  P := 1
  T t := gl1.symm ((t.1 * t.2) ^ w)


/-- Conditions including a uniform polarization. -/
structure PureFor (X : V.Pan n) (w : ℤ) (B : Matrix n n ℂ) : Prop where
  et : ContinuousEt X
  mhs (x : DOpen f) (γ : πpath a x) : X.IsMHS (.hod x γ)
  pure (x : DOpen f) (γ : πpath a x) : X.PureWeight (.hod x γ) w
  polarization (x : DOpen f) (γ : πpath a x) :
    (X.restrict ⊤ (.hod x γ)).IsPolarization weilParam (line w) B
  loop_int (p : Nat.Primes) (δ : πpath a a) :
    X.T (.et p (V.loop δ)) ∈ Set.range (GeneralLinearGroup.map (n := n) (algebraMap ℤ ℂ))
  loop_isom (p : Nat.Primes) (δ : πpath a a) :
    (X.T (.et p (V.loop δ))).valᵀ * B * (X.T (.et p (V.loop δ))).val = B
  loop_hod (p : Nat.Primes) (δ : πpath a a) (x : DOpen f) (γ : πpath a x) (t : HT) :
    X.T (.et p (V.loop δ)) * X.T (.hod x (δ.trans γ) t) =
      X.T (.hod x γ t) * X.T (.et p (V.loop δ))
  horizontal : Branchwise (fun x γ => X.F (.hod x γ)) H.VHS.Horizontal


/-- Pure variation. -/
def Pure (X : V.Pan n) (w : ℤ) : Prop := ∃ B, PureFor X w B

end View
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
