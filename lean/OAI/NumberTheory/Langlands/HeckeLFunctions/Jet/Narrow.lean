module

public import OAI.NumberTheory.Langlands.ED.Row
import OAI.NumberTheory.Langlands.ED.Width.WidthPSD
import Mathlib.Tactic.FieldSimp

/-!
# Small-step backward propagation along a PSD width interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED

variable {d : Type} [Fintype d]

/-- Backward induction across a PSD interval, by twice-squares that
stay below `r • V`. We may choose `r` arbitrarily small; this is useful
when also needing to stay inside a slightly roomier interval even
one extra pencil step *beyond* the induction. -/
@[elab_as_elim] theorem narrow {V : Width d} {r : ℚ} (hr : 0 < r)
    (P : Width d → Prop) (base : P V)
    (step : ∀ W : Width d, W.Nonneg → ∀ x, (V - (W + twice x)).Nonneg →
      (r • V - twice x).Nonneg → P (W + twice x) → P W)
    (W : Width d) (hw : W.Nonneg) (hwv : (V - W).Nonneg) : P W := by
  let S : AddSubmonoid (Width d) :=
    { carrier := {A | A.Nonneg ∧ ∀ X : Width d, X.Nonneg → (V - (X+A)).Nonneg →
        P (X+A) → P X}
      zero_mem' := ⟨Width.nonneg_zero, fun X _ _ h => (add_zero X) ▸ h⟩
      add_mem' := by
        rintro A B ⟨ha, pa⟩ ⟨hb, pb⟩
        refine ⟨ha.add hb, fun X hx hy h => ?_⟩
        rw [← add_assoc] at hy h
        apply pa X hx _ (pb _ (hx.add ha) hy h)
        rw [← sub_add_cancel (V - _) B, sub_sub]
        exact hy.add hb }
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/r) 1)
  obtain ⟨gn,hn⟩ := max_lt_iff.mp hn
  have pn : (0 : ℚ) < n := by linarith
  have sq (x) : Width.sq x ∈ S := by
    have h := Width.nonneg_sq x
    refine ⟨h, fun X hx hxv p => ?_⟩
    have v : (V - Width.sq x).Nonneg := by
      convert hxv.add hx using 1
      abel
    let y := (1/(2*n) : ℚ) • x
    let q : ℚ := 1 / (2*n^2)
    have le : 0 ≤ r - q := by
      refine sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr ?_)
      nlinarith [mul_le_mul_of_nonneg_right
        (show (n : ℚ) ≤ 2*n^2 by nlinarith) hr.le, (div_lt_iff₀ hr).mp gn]
    have e : twice y = q • Width.sq x := by
      rw [twice, Width.sq_smul, smul_smul]
      congr 1
      unfold q
      field_simp
    have small : (r • V - twice y).Nonneg := by
      convert (v.smul hr.le).add (h.smul le) using 1
      rw [smul_sub, sub_smul, e]
      abel
    have hy : twice y ∈ S :=
      ⟨(Width.nonneg_sq _).smul (by decide), fun X hx hy => step _ hx y hy small⟩
    have a := S.nsmul_mem hy (2*n^2)
    have e' : (↑(2*n^2 : ℕ) : ℚ) * q = 1 := by unfold q; push_cast; field_simp
    rw [e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, e', one_smul] at a
    exact a.2 X hx hxv p
  apply (hwv.mem_of_sq_mem S sq).2 W hw
  · rw [add_sub_cancel .., sub_self]; exact Width.nonneg_zero
  · rwa [add_sub_cancel]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
