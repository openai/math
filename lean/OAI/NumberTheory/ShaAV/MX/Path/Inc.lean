module

public import OAI.NumberTheory.ShaAV.Smooth.Arc
public import OAI.NumberTheory.ShaAV.Inf.Group

/-!
# Infinitesimal grid increments
-/

public section
noncomputable section

namespace SAV.AV.Params

variable {X : AV} (p : X.Params) (l : ℕ)

open Classical in
/-- Increment for a packet on the grid of level `l`.
We will show this is the unique lift of the chart through
multiplication by `2^l` at the identity. -/
def inc : X.Arc (Fin X.g) :=
  if h : ∃ z : X.Arc (Fin X.g), z.base = 0 ∧ (2^l : ℕ) • z = p.arc 0
  then h.choose else 0

@[simp] lemma inc_base : (p.inc l).base = 0 := by
  unfold inc
  split
  · rename_i h; exact h.choose_spec.1
  · rfl

lemma nsmul_inc_of_exists
    (h : ∃ z : X.Arc (Fin X.g), z.base = 0 ∧ (2^l : ℕ) • z = p.arc 0) :
    (2^l : ℕ) • p.inc l = p.arc 0 := by
  rw [inc, dif_pos h]
  exact h.choose_spec.2

end SAV.AV.Params
