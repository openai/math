module

public import OAI.NumberTheory.Langlands.LatticeModifications.Thrust

/-! # Relief tilts along additive bills to the heading -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open _root_.CategoryTheory DG Collapse Lab PIT
open scoped NNRat

def time (t : I) : ℚ≥0 := ⟨t.1,t.2.1⟩

def span (s : Seg) : ℚ≥0 := ⟨s.r.1 - s.l.1, sub_nonneg.mpr s.h.le⟩

@[simp] theorem time_zero : time 0 = 0 := rfl
@[simp] theorem time_one : time 1 = 1 := rfl

theorem time_add_span (s : Seg) : time s.l + span s = time s.r :=
  Subtype.ext (add_sub_cancel ..)


variable {E E' D D' : Type} [AddCommMonoid E] [AddCommMonoid E']
  [Module ℚ≥0 E] [Module ℚ≥0 E'] [AddCommGroup D] [AddCommGroup D']
  {eff : D → Prop} {eff' : D' → Prop}
  (b : E →+ D) (b' : E' →+ D')
  (h : ∀ d, eff (b d)) (h' : ∀ d, eff' (b' d))

/-- Tilt along the bill for a fee. -/
def turnbill (b : E →+ D) (h : ∀ d, eff (b d)) (d : E) :
    Tilt eff where
  off t := -b (time t • d)
  zero := by simp
  goes s := by
    rw [← time_add_span s,add_smul,map_add,neg_sub_neg,add_sub_cancel_left]
    exact h _

@[simp] theorem turnbill_off (d t) :
    (turnbill b h d).off t = -b (time t • d) := rfl

theorem turnbill_eq (f : E →+ E') (g : D → D')
    (e : ∀ d y, g (y - b d) = g y - b' (f d)) (d y t) :
    g y + (turnbill b' h' (f d)).off t = g (y + (turnbill b h d).off t) := by
  rw [turnbill_off, turnbill_off, ← sub_eq_add_neg, ← sub_eq_add_neg, e,
    map_nnrat_smul f]

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
