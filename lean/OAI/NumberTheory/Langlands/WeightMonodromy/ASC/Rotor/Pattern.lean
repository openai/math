module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Send
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Relay
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Markers
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Safe

/-! Normalized tag tap. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open GaloisReciprocity
open ProbabilityTheory Lab

variable {S : Static} {A B : Alphabet}

def volts (A : Alphabet) := Real.sqrt (Real.log (Nat.card A))

def tap (C : Climate S) (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : S.Flag B :=
  C.tag p (1 / volts A)

theorem log_pos (h : 1 < Nat.card A) : 0 < Real.log (Nat.card A) :=
  Real.log_pos (by exact_mod_cast h)

theorem volts_pos (h : 1 < Nat.card A) : 0 < volts A := Real.sqrt_pos.mpr (log_pos h)

theorem volts_sq (A : Alphabet) : volts A ^ 2 = Real.log (Nat.card A) :=
  Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := A)))

/-- Climate axioms, including the one-dimensional law of each tag
(for convenience). -/
structure Breeze (C : Climate S) : Prop extends C.Valid where
  tag_law {A B : Alphabet} (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (t : ℝ) : (C.tag p t).law =
    gaussianReal 0 (t ^ 2 * Real.log (Nat.card A)).toNNReal

namespace Breeze

variable {C : Climate S} (h : Breeze C)

include h

theorem tap_law (ha : 1 < Nat.card A) (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) :
    (tap C p).law = gaussianReal 0 1 := by
  rw [tap, h.tag_law, div_pow, one_pow, volts_sq, one_div,
    inv_mul_cancel₀ (log_pos ha).ne', Real.toNNReal_one]

theorem tap_scale (ha : 1 < Nat.card A) {t : ℝ} (ht : 0 ≤ t) (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) :
    (tap C p).scale (t * volts A) = C.tag p t := by
  have v := volts_pos ha
  rw [tap, h.toValid.scale_tag p _ (by positivity)]
  field_simp

theorem tag_sq (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (t : ℝ) :
    (C.tag p t).pair (C.tag p t) = t^2 * Real.log (Nat.card A) := by
  rw [← Score2.pairing_eq, h.toValid.pairing_tag, sq]

theorem tag_mem (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (t : ℝ) : C.tag p t ∈ Set.range C.embed :=
  ⟨_, (h.toValid.tag_eq p t).symm⟩

theorem tap_exact {p q : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B} (e : p.get = q.get) :
    tap C p = tap C q :=
  h.toValid.tag_eq_hot (by unfold volts; positivity) fun _ _ => by rw [e]

end Breeze
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! The winding marker pattern. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding Lab

variable {R : Arith} [R.Coherent] {S : Static} {M : Mount S R}
  (h : M.Valid) (C : Climate S)

/-- The pattern of normalized marker tags on the register tiles. -/
def pattern : Markers R where
  bundle := M.r.tile
  mark p := send h (tap C p.port)

theorem pattern_graph (Y Z : ALab finiteKit) (f : Y →+ Z) :
    (pattern h C).mark (graph Y Z f) = send h (tap C (feedPort Y Z f)) := by
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
