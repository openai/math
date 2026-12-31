module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Panes
public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Gaussian

/-!
# A rank-one leg and the billing rule

Weights are coordinates for split tori, i.e. indexed by output
basis element, wire and standard row.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

structure Stroke (n : ℕ) (E : Type) where
  step : Step n E
  rank : step.rank = 1
  hn : 2 ≤ n

abbrev Weights (n : ℕ) (E I : Type) := I → E → Fin n → ℤ

namespace Stroke

open Step

variable {n : ℕ} {E I : Type} (s : Stroke n E)

abbrev wire : E := s.step.factor

def shaft : Fin n := ⟨0, lt_of_lt_of_le (by decide) s.hn⟩

def second : Fin n := ⟨1, s.hn⟩

/-- A reference low row and high row, respectively. -/
def low : Fin n := if s.step.down then s.second else s.shaft

def high : Fin n := if s.step.down then s.shaft else s.second

lemma low_not : ¬ s.step.High s.wire s.low := by
  cases d : s.step.down <;> simp [Step.High, wire, low, shaft, second, s.rank, d]

lemma high_is : s.step.High s.wire s.high := by
  cases d : s.step.down <;> simp [Step.High, wire, high, shaft, second, s.rank, d]

def spin : ℤ := if s.step.down then -1 else 1

/-- Expansion exponent at the leg's cocharacter. -/
def span (w : Weights n E I) (i : I) : ℤ :=
  s.spin * w i s.wire s.shaft

/-- Each weight's contribution to the rate. -/
def torque (w : Weights n E I) (i : I) : ℤ :=
  w i s.wire s.low - w i s.wire s.high

lemma torque_eq (w : Weights n E I) (i : I) :
    s.torque w i = s.span w i - s.spin * w i s.wire s.second := by
  cases d : s.step.down <;> simp [torque, span, low, high, spin, d]
  rw [sub_eq_add_neg, add_comm]

variable [Fintype I] (w : Weights n E I)
  (D : I → Prop) [DecidablePred D]

/-- A layer expanding on the axes `D` should pay this bill. -/
def bill : Bill E where
  rate := ∑ i, if D i then s.torque w i else 0
  axle e := ∑ i, if D i then w i e s.low else 0

lemma high_exponent :
    (s.bill w D).axle s.wire - (s.bill w D).rate =
      ∑ i, if D i then w i s.wire s.high else 0 := by
  simp only [bill, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [torque]

variable [Fintype E] [DecidableEq E] {A R : Type} [CommRing A] [CommRing R] {t : A}

/-- Identify any character paying the bill on the diagonal torus. -/
theorem fingerprint [IsLocalRing A] (splitOne : SplitsOne A)
    (f : A →+* R) (hf : f t = 0) (χ : s.step.Edge t →* Rˣ)
    (hχ : ∀ e j u, χ (screw s.step t e j u) =
      Units.map f.toMonoidHom u ^ (∑ i, if D i then w i e j else 0)) :
    χ = ((s.bill w D).voice s.step).comp (Edge.map f hf) := by
  apply character_unique χ splitOne
  intro e j u
  rw [MonoidHom.comp_apply, screw_map, voice_screw]
  split
  next h =>
    rcases h with ⟨rfl,h⟩
    have same : _ ↔ _ := iff_of_true h s.high_is
    rw [screw_same χ same, hχ, high_exponent]
  next h =>
    have same : s.step.High e j ↔ s.step.High e s.low := by
      by_cases he : s.step.factor = e
      · subst e; exact iff_of_false (fun hh => h ⟨rfl,hh⟩) s.low_not
      · simp [High, Ne.symm he]
    rw [screw_same χ same, hχ]
    rfl

end Stroke

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
