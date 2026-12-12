module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Cov

/-!
# Operator tests

*Arithmetic estimates* §8 L19604–13 and L19695–727.
At the Laurent stage the operators are on the *lattice*, only
assumed rational-linear. We write `Trial` for a family indexed by
three labels (the ambient system, target and unit); no equality
of operators on coincidence of these objects is required.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

variable {K : Type} [Field K]

structure Rich (S : Set K⟦X⟧) : Prop where
  onto : ∀ c : K, ∃ a ∈ S, PowerSeries.constantCoeff a = c
  uniformizer : ∃ u : K⟦X⟧ˣ, PowerSeries.X * u.val ∈ S

abbrev PairIx := Unit ⊕ Unit

def ModuleFlag.graph (a : K⟦X⟧) : ModuleFlag K⸨X⸩ PairIx :=
  fun i => if i ≤ 0 then ⊤
    else if i = 1 then Submodule.span _ {Sum.elim (fun _ => 1) (fun _ => ↑a)}
    else ⊥

variable [CharZero K]

abbrev Op (K : Type) [Field K] [CharZero K] (n : Type) :=
  Module.End ℚ (n → K⟦X⟧)

variable {n : Type}

def copies (T : Op K n) : Op K (PairIx × n) where
  toFun v j := T (fun i => v (j.1, i)) j.2
  map_add' v w := funext fun j => congrFun
    (map_add T (fun i => v (j.1, i)) (fun i => w (j.1, i))) j.2
  map_smul' b v := funext fun j => congrFun
    (T.map_smul b (fun i => v (j.1, i))) j.2

def Loss (l : ℤ) (F : ModuleFlag K⸨X⸩ n) (T : Op K n) : Prop :=
  ∀ i, ∀ v ∈ F.integral i, T v ∈ F.integral (i-l)

/-- Tests with up to the indicated number of graph factors.
Recursively tensors a new graph on the left; thus tests every list
(tensors right-parenthesized, the input flag at right). -/
def Tests (S : Set K⟦X⟧) (l : ℤ) : ℕ → {n : Type} → ModuleFlag K⸨X⸩ n → Op K n → Prop
  | 0, _, F, T => Loss l F T
  | q+1, _, F, T => Loss l F T ∧
      ∀ a ∈ S, Tests S l q ((ModuleFlag.graph a).tensor F) (copies T)

/-- The three operators. -/
abbrev Trial (K : Type) [Field K] [CharZero K] (e x : Type) :=
  Op K e × Op K x × Op K Unit

variable {e x v p : Type}

abbrev Trial.ambient (T : Trial K e x) := T.1
abbrev Trial.target  (T : Trial K e x) := T.2.1
abbrev Trial.unit    (T : Trial K e x) := T.2.2

section

variable {R : Type} [CommRing R]
variable [Fintype e] [Fintype p]

/-- Membership in the recorded relation R, in de Rham coordinates. -/
def InRecord (π : Matrix v e R) (J : Matrix v p R) (ρ : Matrix (x ⊕ Unit) p R)
    (u : e → R) (z : x → R) (a : Unit → R) : Prop :=
  ∃ w, π *ᵥ u = J *ᵥ w ∧ ρ *ᵥ w = Sum.elim z a

end

variable [Fintype e] [Fintype p]

/-- Keeps the two recorded subobjects over the power series ring. -/
structure Keeps (π : Matrix v e K) (J : Matrix v p K) (ρ : Matrix (x ⊕ Unit) p K)
    (T : Trial K e x) : Prop where
  kernel : ∀ u, castA π *ᵥ u = 0 → castA π *ᵥ T.ambient u = 0
  record : ∀ u z a, InRecord (castA π) (castA J) (castA ρ) u z a →
    InRecord (castA π) (castA J) (castA ρ) (T.ambient u) (T.target z) (T.unit a)

/-- Operator tests of Lemma 8.10. `moving` is the set of moving
flags, `je`, `jx`, `ju` say which one-step flags are used. -/
structure Passes (π : Matrix v e K) (J : Matrix v p K) (ρ : Matrix (x ⊕ Unit) p K)
    (moving : Set (ModuleFlag K⸨X⸩ e)) (S : Set K⟦X⟧) (m : ℕ) (je jx ju : ℤ)
    (T : Trial K e x) : Prop where
  keeps : Keeps π J ρ T
  move : ∀ F ∈ moving, Tests S m (m+1) F T.ambient
  ambient : Tests S m (m+1) (ModuleFlag.jump je) T.ambient
  target : Tests S m (m+1) (ModuleFlag.jump jx) T.target
  unit : Tests S m (m+1) (ModuleFlag.jump ju) T.unit

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
