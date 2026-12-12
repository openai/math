module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed

/-! # Bounds on weights from bounds on Hodge indices -/

public section

namespace OAI.NumberTheory.Transcendence.Groups

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W F G : ℤ → Submodule ℂ V} {a b w : ℤ}

lemma IsOpposed.W_bot_of_top (h : IsOpposed W F G)
    (ha : F a = ⊤) (hb : G b = ⊤) (hw : w < a+b) : W w = ⊥ := by
  obtain ⟨m,hm⟩ := h.botW
  rcases le_total w m with e|e
  · exact bot_unique (hm ▸ h.monoW e)
  induction w, e using Int.leInduction with
  | base => exact hm
  | succ n _ ih =>
    let q := n+1+1 - a
    have hq : G q = ⊤ := top_unique (hb ▸ h.antiG (by unfold q; omega))
    have d := h.disjoint (n+1) a q (by unfold q; omega)
    simpa [ha,hq,ih (by omega)] using d

lemma IsOpposed.W_top_of_bot (h : IsOpposed W F G)
    (ha : F a = ⊥) (hb : G b = ⊥) (hw : a+b-2 ≤ w) : W w = ⊤ := by
  obtain ⟨m,hm⟩ := h.topW
  rcases le_total m w with e|e
  · exact top_unique (hm ▸ h.monoW e)
  induction w, e using Int.leInductionDown with
  | base => exact hm
  | pred n _ ih =>
    let q := n+1-a
    have hq : G q = ⊥ := bot_unique (hb ▸ h.antiG (by unfold q; omega))
    have d := h.spanning n a q (by unfold q; omega)
    simpa [ha,hq,ih (by omega)] using d

end

variable {n : Type} [DecidableEq n] [Fintype n] (M : MHS n) {a w : ℤ}

lemma MHS.W_bot_of_F (ha : M.F a = ⊤) (hw : w < 2*a) : M.W w = ⊥ :=
  M.opposed.W_bot_of_top ha (by rw [ha,map_top]) (by omega)

lemma MHS.W_top_of_F (ha : M.F (a+1) = ⊥) (hw : 2*a ≤ w) : M.W w = ⊤ :=
  M.opposed.W_top_of_bot ha (by rw [ha,map_bot]) (by omega)

theorem MHS.eq_step_of_F (ha : M.F a = ⊤) (hb : M.F (a+1) = ⊥) : M = MHS.step n a := by
  apply MHS.ext
  · funext w; rw [MHS.step_W, stepW]
    split
    · exact M.W_top_of_F hb (by omega)
    · exact M.W_bot_of_F ha (by omega)
  · funext p; rw [MHS.step_F, stepF]
    split
    · exact top_unique (ha ▸ M.opposed.antiF (by omega))
    · exact bot_unique (hb ▸ M.opposed.antiF (by omega))

end OAI.NumberTheory.Transcendence.Groups
