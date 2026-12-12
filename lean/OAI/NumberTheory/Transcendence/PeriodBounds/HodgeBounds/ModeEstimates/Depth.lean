module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LayoutData
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.PairedAnnuli

/-!
# Sector and depth choices for the adapter

*Arithmetic estimates* H and K. \(S\) in **base** units (as throughout).
Depth window \(D\) is any sufficiently large constant (we take
natural). In H can take both depths equal; one variable is ghost.

Building on AnnularComparison and WindingLayout, Puiseux sector API. Default lift as in
GripAPI (invQParam).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open MarkedSystems Puiseux Real

variable [Digit] {V : Chapel}

namespace Tent

structure Eye (t : Tent V) where
  z : ℂ
  spec : q z = t.c

variable (t : Tent V)

def eye : Eye t where
  z := Function.Periodic.invQParam 1 t.c
  spec := by
    rw [q_eq]
    exact Function.Periodic.qParam_right_inv one_ne_zero (Complex.ofReal_ne_zero.mpr t.c_pos.ne')

variable {t}

/-- Any lift. -/
theorem exists_eye (e : ℕ+) (w : ℂ) (h : w ^ e.val = t.c) :
    ∃ v : Eye t, q (v.z / e.val) = w := by
  have wn : w ≠ 0 := by
    intro e0
    rw [e0, zero_pow e.pos.ne'] at h
    exact Complex.ofReal_ne_zero.mpr t.c_pos.ne' h.symm
  let z := (e.val : ℂ) * Function.Periodic.invQParam 1 w
  have hz : q (z / e.val) = w := by
    unfold z
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr e.pos.ne'), q_eq]
    exact Function.Periodic.qParam_right_inv one_ne_zero wn
  refine ⟨⟨z, ?_⟩, hz⟩
  rw [← q_div_pow z e, hz, h]

variable (t)

/-- A starting depth, safe for both variables. -/
def safeStart : ℝ := 1 + max (-log t.c) (-log t.rs)

theorem safeStart_w : exp (-t.safeStart) < t.c := by
  rw [← lt_log_iff_exp_lt t.c_pos]
  unfold safeStart
  linarith [le_max_left (-log t.c) (-log t.rs)]

theorem safeStart_s : exp (-t.safeStart) < t.rs := by
  rw [← lt_log_iff_exp_lt t.rs_pos]
  unfold safeStart
  linarith [le_max_right (-log t.c) (-log t.rs)]

theorem safeStart_pos : 0 < t.safeStart :=
  neg_neg_iff_pos.mp (exp_lt_one_iff.mp ((t.safeStart_w.trans t.c_lt).trans t.c'_one))

end Tent

namespace ModeEstimates

structure Depth (t : Tent V) (S : Bool → ℝ) : Prop where
  pos (j : Bool) : 0 < S j
  w : exp (-S false) < t.c

structure Pool (t : Tent V) (S : Bool → ℝ) : Prop extends Depth t S where
  s : exp (-S true) < t.rs

variable {t : Tent V} {S : Bool → ℝ}

theorem Pool.of_ge (h : ∀ j, t.safeStart ≤ S j) : Pool t S where
  pos j := t.safeStart_pos.trans_le (h j)
  w := (exp_le_exp.mpr (neg_le_neg (h false))).trans_lt t.safeStart_w
  s := (exp_le_exp.mpr (neg_le_neg (h true))).trans_lt t.safeStart_s

def Depth.annulusPair (h : Depth t S) (v : t.Eye) (e : ℕ+) : AnnularComparison.PairedAnnuli where
  S := S false
  c := t.c
  c' := t.c'
  left_lt := h.w
  lt_right := t.c_lt
  right_le := t.c'_one.le
  e := e
  root := q (v.z / e.val)
  norm_root_pow := by rw [← norm_pow, q_div_pow, v.spec, Complex.norm_of_nonneg t.c_pos.le]

/-- Parameter fit. In addition usually `Depth`, and sometimes
`safeStart` is in range. -/
structure Fit (k η : ℝ) (S : Bool → ℝ) (D : ℕ) : Prop where
  two : 2 ≤ k
  pos : 0 < η
  one : η ≤ 1
  order : S true ≤ S false
  d_pos : 0 < D
  high : S false ≤ D * k

end ModeEstimates
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
