module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Gauge
public import OAI.NumberTheory.RankCircuits.XL.Gal.Adj
public import OAI.NumberTheory.RankCircuits.XL.Patch.Wash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p q : Nat.Primes} {r : LRes p q}

/-- Local coordinates on a chamber, with an upper bound on the algebra
in terms of colors. -/
structure Chart (b : Gauge r) (c : Set (Lifting r)) where
  Index : Type
  Labels : Type
  finiteIndex : Finite Index
  finiteLabels : Finite Labels
  dim : Nat.card Labels = r.h0 + (if q = p then 3 else 0)
  tone : Wash.Tone Index Labels
  clear : q ≠ p → tone.Clear
  coord : Index → Lifting r → QL p
  small {V} (hv : V ∈ c) (i) : ‖coord i V‖ < 1
  generation {ι : Type} [Finite ι] {z : ι → Lifting r} (hz : ∀ i, z i ∈ c)
      {R : Subalgebra ℤ_[p] (ι → QL p)} :
    EntriesIn R (b.slice ∘ z) ↔ ∀ i, coord i ∘ z ∈ R
  ties {ι : Type} [Finite ι] {z : ι → Lifting r} (hz : ∀ i, z i ∈ c) :
    Wash.Ties p tone (fun i => coord i ∘ z)

attribute [instance] Chart.finiteIndex Chart.finiteLabels

lemma Chart.ink {b : Gauge r} {c} (ch : Chart b c) {V : Lifting r}
    (hv : V ∈ c) (hs : V.Solid) (i) : IsInk (ch.coord i V) :=
  isInk_iff_unit.mpr ((ch.generation (z := fun _ : Unit => V) (fun _ => hv)).mp
    (b.entries_slice (solid_iff_unit.mp hs)) i)

/-- Local chart specification at p itself (AtP task). -/
class AtP : Prop where
  chart {p : Nat.Primes} (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5) (r : LRes p p) :
    ∃ b : Gauge r, Nonempty (Chart b Set.univ)

end OAI.NumberTheory.RankCircuits.XL.Gal
