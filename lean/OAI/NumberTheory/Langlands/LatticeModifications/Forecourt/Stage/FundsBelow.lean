module

public import OAI.NumberTheory.Langlands.LatticeModifications.Forecourt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Restricts
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Jog.QuakeJog
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
import OAI.NumberTheory.Langlands.LatticeModifications.Glimmer

/-!
# Wage comparison for poses

Pointwise reading intended after scalar normalization (so comparison
factor one). Width map extends by zero to larger palette.
Tests Quote legs respecting pose-related calls.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p}

open Supply

namespace Forecourt.Stage

variable {x y : Forecourt l} {f g : Face}

/-- If the Call condition compares at each pose-pair, we can move the wages.
Say this for *any* relation containing the pose-pairs. Equivalent to just
the comparison for the smallest such relation; see `FundsBelow.of`. -/
def FundsBelow (a : x.Stage f) (b : y.Stage g) (J : S.Jog)
    (μ : a.book.Stamp) (ν : b.book.Stamp) : Prop :=
  ∀ r : x.A.Call → y.A.Call → Prop,
    (∀ i j, J.Rel i j → r (x.call i) (y.call j)) →
    a.book.FromBelow b.book r (f.extendTo g) 1 μ ν

lemma FundsBelow.of {a : x.Stage f} {b : y.Stage g} {J : S.Jog}
    {μ : a.book.Stamp} {ν : b.book.Stamp}
    {r : x.A.Call → y.A.Call → Prop}
    (h : a.book.FromBelow b.book r (f.extendTo g) 1 μ ν)
    (hr : ∀ i j, r i j → ∃ s t, J.Rel s t ∧ x.call s = i ∧ y.call t = j) :
    a.FundsBelow b J μ ν := by
  intro r' sub q m n hm hn i j
  let k : q.Leg (b.book.quote n hn) r (f.extendTo g) := { j with
    run := fun hc hd h => j.run hc hd (by
      obtain ⟨s,t,hst,rfl,rfl⟩ := hr _ _ h
      exact sub _ _ hst)
  }
  exact h i k

lemma FundsBelow.still {a : x.Stage f} {b : x.Stage g}
    {μ : a.book.Stamp} {ν : b.book.Stamp}
    (h : a.FundsBelow b .still μ ν) :
    a.book.FromBelow b.book Eq (f.extendTo g) 1 μ ν :=
  h _ fun _ _ xy => congrArg _ (eq_of_heq xy.2)

/-- Continue a pose comparison (on the same face) through pure palette enlargement. -/
lemma FundsBelow.chain {a : x.Stage f} {b : y.Stage f} {c : y.Stage g} {J : S.Jog}
    {μ : a.book.Stamp} {ν : b.book.Stamp} {ω : c.book.Stamp}
    (h : a.FundsBelow b J μ ν)
    (k : b.book.FromBelow c.book Eq (f.extendTo g) 1 ν ω)
    (w : b.book.Restricts c.book (f.extendTo g)) :
    a.FundsBelow c J μ ω := by
  intro r hr
  have j := h r hr
  simpa only [Face.extendTo_self, LinearMap.comp_id, mul_one] using
    w.chain (fun _ hx => rxExtend_nonneg hx) j k

end Forecourt.Stage
end OAI.NumberTheory.Langlands.LatticeModifications
