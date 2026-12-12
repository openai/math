module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight

/-!
# Modular forms packet labels for modularity

We use the actual newforms of weight m+2. Normalization *arithmetic*,
including at ramified primes.

Also, `Entry` for the labels including a nonnegative cyclotomic twist.
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence

namespace MixedTate.Modular.Weight.Newform

variable {m : ℕ} (f : Newform m)

/-- Good primes of a newform. -/
def Good (q : Primes) : Prop := ¬ (q : ℕ) ∣ f.level

/-- Standard Hecke eigenvalue, used at good q. -/
def T (q : Primes) : ℂ := f.a q

/-- Central eigenvalue, used at good q. -/
def S (q : Primes) : ℂ := (q : ℂ)^m * f.eps (q : ℕ)

theorem good_cofinite : ∀ᶠ q in cofinite, f.Good q := by
  change {q : Primes | ¬ ¬ (q : ℕ) ∣ f.level}.Finite
  exact ((Set.finite_Iic f.level).preimage (f := fun q : Primes => (q : ℕ))
    Subtype.val_injective.injOn).subset (fun _ h => Nat.le_of_dvd f.positive (not_not.mp h))

end MixedTate.Modular.Weight.Newform

namespace Modularity

abbrev NF := MixedTate.Modular.Weight.Newform

/-- Newform with twist. -/
structure Entry where
  m : ℕ
  i : ℕ
  f : NF m

namespace Entry

variable (e : Entry)

/-- Total weight. -/
def wt : ℕ := e.m + 2 + 2 * e.i

def T (q : Primes) : ℂ := (q : ℂ)^e.i * e.f.T q

def S (q : Primes) : ℂ := (q : ℂ)^(2 * e.i) * e.f.S q

abbrev Good (q : Primes) : Prop := e.f.Good q

theorem S_wt (q : Primes) : e.S q = (q : ℂ)^(e.wt - 2) * e.f.eps (q : ℕ) := by
  rw [S, MixedTate.Modular.Weight.Newform.S, ← mul_assoc, ← pow_add]
  rw [show e.wt - 2 = 2 * e.i + e.m by unfold wt; omega]

end Entry

end OAI.NumberTheory.Transcendence.Modularity
