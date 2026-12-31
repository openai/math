module

public import OAI.NumberTheory.Langlands.BandPhase

/-!
# Regular selections of labels

The inertia rows retained on a high side; phase occupation and contact bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PhaseData

variable {G : Type*} (P : PhaseData G)

open Classical in
/-- Selected labels in an inertia row. -/
def fiber (S : Finset G) (r : P.Row) : Finset G := S.filter (P.row · = r)

open Classical in
/-- Occupied rows, as a finite set. -/
def rows (S : Finset G) : Finset P.Row := S.image P.row

/-- Rows in a circle with some selected label. -/
def support (S : Finset G) : Set P.Row :=
  {r | ∃ g ∈ S, P.Rel r (P.row g)}

/-- On each circle in the support, exactly one row every `f` steps is occupied,
and exactly `k` labels in such a row are retained.

This `f` can be smaller than `P.f` (period upstairs);
typically it is the residue degree of a fixed coarse field. -/
structure Regular (S : Finset G) (f k : ℕ) : Prop where
  nonempty : S.Nonempty
  f_pos : 0 < f
  count {r : P.Row} : (P.fiber S r).Nonempty → (P.fiber S r).card = k
  step {r : P.Row} : (P.fiber S r).Nonempty →
    ∀ i : ℤ, (P.fiber S ((P.step ^ i) r)).Nonempty ↔ ↑f ∣ i

/-- Contact budget per selected label. -/
def ContactLE (S : Finset G) (b : ℝ) : Prop :=
  ∀ g ∈ S, ∑ h ∈ S, P.contact g h ≤ b

/-- Thin uniformly on occupied rows. -/
structure Thins (S T : Finset G) (k : ℕ) : Prop where
  subset : T ⊆ S
  count {r : P.Row} : (P.fiber S r).Nonempty → (P.fiber T r).card = k

end OAI.NumberTheory.Langlands.PhaseData
