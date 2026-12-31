module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Chart
import Mathlib.Tactic.Linarith

/-!
# Order and interpolation in score charts
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Chart

variable {L X : Type*} [Lattice L] [Ranked L] [Window L] [TopologicalSpace X]
variable {o : L} {m : Mean X} (C : Chart o m)
variable {x y : L} {f g h : X → ℝ}

theorem gap_eq (hf : C.reads x f) (hg : C.reads y g) :
    gap x y = m.expect (fun u => max (f u - g u) 0) := by
  have e : (fun u => max (f u - g u) 0) = (fun u => (f ⊔ g) u - g u) := by
    funext u
    rw [Pi.sup_apply,sup_sub,sub_self]
  rw [e, m.expect_sub, ← C.rk_eq (C.sup hf hg), ← C.rk_eq hg, Langlands.gap_eq]
  ring

theorem le_iff (hf : C.reads x f) (hg : C.reads y g) :
    x ≤ y ↔ f ≤ g := by
  have cont := ((C.continuous hf).sub (C.continuous hg)).max (continuous_const (y := 0))
  rw [← gap_nonpos, C.gap_eq hf hg]
  refine ⟨fun h u => ?_,fun h => m.le cont fun u => max_le (sub_nonpos.mpr (h u)) le_rfl⟩
  by_contra! lt
  exact h.not_gt (C.full _ cont (fun _ => le_max_right ..)
    ⟨u,(sub_pos.mpr lt).trans_le (le_max_left ..)⟩)

theorem eq_iff (hf : C.reads x f) (hg : C.reads y g) :
    x = y ↔ f = g := by
  rw [le_antisymm_iff,C.le_iff hf hg,C.le_iff hg hf,← le_antisymm_iff]

theorem reads_blend {t : Fraction} (hf : C.reads x f) (hg : C.reads y g)
    (hh : C.reads (blend t x y) h) (u : X) :
    h u = (1-t.val)*f u + t.val*g u := by
  let s := g u - f u
  have b : g u + (t.val-1)*s = f u + t.val*s := by unfold s; ring
  rw [show (1-t.val)*f u + t.val*g u = f u + t.val*s by unfold s; ring]
  apply le_antisymm
  · have hi := (C.le_iff hh (C.sup (C.shift hf _) (C.shift hg _))).mp
      (blend_upper t x y s) u
    rw [Pi.sup_apply,b,sup_idem] at hi
    exact hi
  · have lo := (C.le_iff (C.inf (C.shift hf _) (C.shift hg _)) hh).mp
      (blend_lower t x y s) u
    rw [Pi.inf_apply,b,inf_idem] at lo
    exact lo

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Chart
