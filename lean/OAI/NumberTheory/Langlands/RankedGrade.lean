module

public import OAI.NumberTheory.Langlands.Subrank
import Mathlib.Tactic.Linarith

/-!
# Grading cuts

Grading in modular lattices with valuations. `grCut a b x` is the lift in the original
lattice of `RankIcc.cut` when `a ≤ b`. This form (no proof arguments; compute in original
lattice) may be more convenient when endpoints vary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [Lattice L] {a b c d : L} {x : L}

/-- Clip to the interval by restricting then projecting. -/
def grCut (a b x : L) : L := x ⊓ b ⊔ a

theorem le_grCut : a ≤ grCut a b x := le_sup_right
theorem grCut_le (h : a ≤ b) : grCut a b x ≤ b := sup_le inf_le_right h

theorem grCut_mono {x y : L} (hac : a ≤ c) (hbd : b ≤ d) (hxy : x ≤ y) :
    grCut a b x ≤ grCut c d y :=
  sup_le_sup (inf_le_inf hxy hbd) hac

theorem grCut_eq_self (h : a ≤ x) (h' : x ≤ b) : grCut a b x = x := by
  rw [grCut, inf_eq_left.mpr h', sup_eq_left.mpr h]

@[simp] theorem grCut_diag (a x : L) : grCut a a x = a :=
  sup_eq_right.mpr inf_le_right

@[simp] theorem grCut_lo_bot [OrderBot L] (b x : L) : grCut ⊥ b x = x ⊓ b := sup_bot_eq _
@[simp] theorem grCut_hi_top [OrderTop L] (a x : L) : grCut a ⊤ x = x ⊔ a := by
  rw [grCut, inf_top_eq]

section Modular

variable [IsModularLattice L]

theorem grCut_alt (h : a ≤ b) (x : L) : grCut a b x = (x ⊔ a) ⊓ b := by
  rw [grCut, sup_comm x, sup_inf_assoc_of_le _ h, sup_comm]

/-- Restrict to the first grade. -/
theorem grCut_inf (hab : a ≤ b) (hbc : b ≤ c) (x : L) :
    grCut a c x ⊓ b = grCut a b x := by
  rw [grCut_alt (hab.trans hbc), grCut_alt hab, inf_assoc, inf_eq_right.mpr hbc]

end Modular

/-- Project to the second grade. -/
theorem grCut_sup (hab : a ≤ b) (x : L) :
    grCut a c x ⊔ b = grCut b c x := by
  rw [grCut, grCut, sup_assoc, sup_eq_right.mpr hab]

theorem grCut_grCut [IsModularLattice L] (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (x : L) :
    grCut b c (grCut a d x) = grCut b c x := by
  rw [grCut, grCut_inf (hab.trans hbc) hcd, grCut_sup hab]

namespace Subrank

variable (r : Subrank L)

theorem grCut_sub (hab : a ≤ b) (x : L) :
    r (grCut a b x) - r a = r (x ⊓ b) - r (x ⊓ a) := by
  have h := r.mod (x ⊓ b) a
  rw [inf_assoc, inf_eq_right.mpr hab] at h
  unfold grCut
  linarith

theorem gap_grCut_le (a b c d x y : L) :
    r.gap (grCut a b x) (grCut c d y) ≤ r.gap a c + r.gap b d + r.gap x y := by
  have h₁ := (le_add_of_nonneg_left (r.gap_nonneg _ _)).trans (r.gap_sup_inf x y b d)
  have h₂ := (le_add_of_nonneg_right (r.gap_nonneg _ _)).trans
    (r.gap_sup_inf (x ⊓ b) (y ⊓ d) a c)
  unfold grCut
  linarith

theorem dist_grCut_le (a b c d x y : L) :
    r.dist (grCut a b x) (grCut c d y) ≤ r.dist a c + r.dist b d + r.dist x y := by
  unfold dist
  linarith [r.gap_grCut_le a b c d x y, r.gap_grCut_le c d a b y x]

theorem gap_grCut_add [IsModularLattice L] (hab : a ≤ b) (hbc : b ≤ c) (x y : L) :
    r.gap (grCut a b x) (grCut a b y) + r.gap (grCut b c x) (grCut b c y) ≤
      r.gap (grCut a c x) (grCut a c y) := by
  rw [← grCut_inf hab hbc, ← grCut_inf hab hbc y,
    ← grCut_sup hab, ← grCut_sup hab y, add_comm]
  exact (r.gap_sup_inf _ _ _ _).trans_eq (by rw [gap_self, add_zero])

theorem dist_grCut_add [IsModularLattice L] (hab : a ≤ b) (hbc : b ≤ c) (x y : L) :
    r.dist (grCut a b x) (grCut a b y) + r.dist (grCut b c x) (grCut b c y) ≤
      r.dist (grCut a c x) (grCut a c y) := by
  unfold dist
  linarith [r.gap_grCut_add hab hbc x y, r.gap_grCut_add hab hbc y x]

end Subrank

section Ranked

variable [Ranked L]

theorem rk_grCut_sub (hab : a ≤ b) (x : L) :
    rk (grCut a b x) - rk a = rk (x ⊓ b) - rk (x ⊓ a) :=
  (Ranked.subrank L).grCut_sub hab x

theorem gap_grCut_le (a b c d x y : L) :
    gap (grCut a b x) (grCut c d y) ≤ gap a c + gap b d + gap x y :=
  (Ranked.subrank L).gap_grCut_le ..

theorem gap_grCut_add (hab : a ≤ b) (hbc : b ≤ c) (x y : L) :
    gap (grCut a b x) (grCut a b y) + gap (grCut b c x) (grCut b c y) ≤
      gap (grCut a c x) (grCut a c y) :=
  (Ranked.subrank L).gap_grCut_add hab hbc x y

end Ranked
end OAI.NumberTheory.Langlands
