module
public import OAI.NumberTheory.ShaFiniteness.Jets.Disk
public import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
## Local coordinate bounds

Constants in these uniform estimates are deliberately loose; what matters for
jet bounds is exponential dependence on jet orders and integrality whenever
all inputs cost 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter

variable {E : Geo} {w : World} {P Q : Pt} {M : ℝ}

lemma x_upper (E : Geo) (w : World) (P) :
    w.v ((x E).eval P) * E.rho w P ^ 2 ≤ E.slack w ^ 3 := by
  rw [eval_x]
  mist only [E.delta_xy w P]

lemma y_upper (E : Geo) (w : World) (P) :
    w.v ((y E).eval P) * E.rho w P ^ 3 ≤ E.slack w ^ 8 := by
  rw [eval_y]
  mist only [E.delta_xy w P]

lemma x_lower (hne : P ≠ 0) (hp : E.rho w P * E.slack w ^ 32 < 1) :
    1 ≤ w.v ((x E).eval P) * E.rho w P ^ 2 * E.slack w ^ 3 := by
  rw [eval_x]
  mist only [hp, E.delta_x w hne]

attribute [local mist_rule] World.v_sub in
lemma y_lower (hne : P ≠ 0) (hp : E.rho w P * E.slack w ^ 32 < 1) :
    1 ≤ w.v ((y E).eval P) * E.rho w P ^ 3 * E.slack w ^ 8 := by
  have h : (x E).eval P ^ 3 = (y E).eval P ^ 2 - E.a * (x E).eval P - E.b := by
    rw [eval_x, eval_y, show _ = _ from E.on hne]; ring
  mist only [hp, x_lower hne hp, E.v_coeff w, congrArg w.v h]

lemma xy_jump (hne : P ≠ 0) (hp : E.rho w P * E.slack w ^ 32 < 1) :
    (x E).Jump P 0 ∧ (y E).Jump P 0 := by
  simp only [jump_zero_iff, ← w.v.pos_iff]
  mist only [x_lower hne hp, y_lower hne hp]

lemma u_local (hp : E.rho w P * E.slack w ^ 32 < 1) :
    (u E).Reg P ∧
      w.v ((u E).eval P) ≤ E.rho w P * E.slack w ^ 12 ∧
      E.rho w P ≤ w.v ((u E).eval P) * E.slack w ^ 12 := by
  rcases eq_or_ne P 0 with rfl|hne
  · exact ⟨reg_u E, by simp [(jump_u E).van.eval_eq]⟩
  obtain ⟨hx,hy⟩ := xy_jump hne hp
  rw [u, eval_div hx.reg hy]
  refine ⟨hx.reg.over hy, ?_⟩
  mist only [x_upper E w P, y_upper E w P, x_lower hne hp, y_lower hne hp]

lemma param_local (hp : E.rho w (Q-P) * E.slack w ^ 32 < 1) :
    (param E P).Reg Q ∧
      w.v ((param E P).eval Q) ≤ E.rho w (Q-P) * E.slack w ^ 12 ∧
      E.rho w (Q-P) ≤ w.v ((param E P).eval Q) * E.slack w ^ 12 := by
  simpa only [param, reg_shift, eval_shift, ← sub_eq_add_neg] using u_local hp

lemma param_jump (hp : E.rho w (Q-P) * E.slack w ^ 32 < 1) (hne : Q ≠ P) :
    (param E P).Jump Q 0 := by
  rw [jump_zero_iff, ← w.v.pos_iff]
  mist only [(param_local hp).2.2, E.rho_pos w (sub_ne_zero.mpr hne)]

lemma rho_nsmul {d : ℕ} (hs : E.slack w ≤ M)
    (hn : w.loss d ≤ M) (hd : 1 ≤ w.v (d:ℂ) * M)
    (hp : E.rho w P * M ^ 2 < 1) :
    E.rho w P ≤ E.rho w (d • P) * M := by
  cases w with
  | fin e =>
    rw [E.rho_exact _ d (by mist only [hs,hd,hp])]
    mist only [hd]
  | inf s =>
    rw [E.rho_inf] at hp
    rw [E.rho_inf, E.rho_inf, map_nsmul]
    let Q := E.auto s P
    have h : ‖d • Q.up‖ = d * ‖Q‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Pt.norm_up]
      simp
    have hm : 2 ≤ M := le_trans (by simp) hs
    have eq : ‖d • Q‖ = d * ‖Q‖ := by
      simpa only [map_nsmul, pr_up, h] using
        (norm_pr (z := d • Q.up) (by rw [h]; mist only [hp, hm, hn]))
    rw [eq]
    mist only [hd]

namespace Disk

variable {D : Disk E w}

def Tiny (D : Disk E w) : Prop := D.r * E.slack w ^ 32 ≤ 1

lemma Tiny.lt (h : D.Tiny) (hp : P ∈ D) :
    E.rho w (P-D.center) * E.slack w ^ 32 < 1 := by
  mist only [h, D.mem_iff.mp hp] unfold [Tiny]

lemma Tiny.half (h : D.Tiny) : D.half.Tiny := by
  rw [Tiny, half_r]
  mist only [h] unfold [Tiny]

lemma Tiny.recenter (h : D.Tiny) (P) : (D.recenter P).Tiny := h

lemma Tiny.param (h : D.Tiny) : D.Holds (FF.param E D.center) (D.r * E.slack w ^ 12) :=
  ⟨fun hp => (param_local (h.lt hp)).1, fun hp =>
    (param_local (h.lt hp)).2.1.trans (by mist only [D.mem_iff.mp hp])⟩

end Disk

end OAI.NumberTheory.ShaFiniteness.Jets
