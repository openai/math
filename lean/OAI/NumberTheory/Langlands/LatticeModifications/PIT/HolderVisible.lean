module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holder
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.VigilSight
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! The display of a holder sees scalar cost. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac

namespace Holder

variable {B : Bench} {p : Lamp B} {h : Holder p}

lemma Valid.cost_alpha_le (k : h.Valid) {t : ℝ} (t0 : 0 ≤ t) (X : B.N) :
    p.factor * (len p.C (p.eval X) - (len p.C).rk ((h.alpha t).app (p.eval X))) ≤
      (t / h.width) * B.rank X := by
  let i : Mor (p.eval X) (p.eval X) := (h.alpha t).app _
  let Y : h.C := h.c.ev X
  have e : h.showCut (X := X) ((tau t Y).pull ⊥) = i.ker := by
    rw [k.pull t (h.shelf.bot X), k.bot]
    exact i.pull_bot
  have c : h.c.size (X := X) ((tau t Y).pull ⊥) = max (min t h.g.W) 0 * B.rank X := by
    have := (len h.C).balanced_of_tau
    change (len h.C).sb ((tau t Y).pull ⊥) = _
    rw [Mor.pull_bot, tau_ker, Length.sb_K, ← k.rank]
    exact h.g.h ..
  change p.factor * (_ - (len p.C).rk i) ≤ _
  rw [← (len p.C).ker_add_rk i, add_sub_cancel_right, ← e, k.length (k.sal_pull t (h.shelf.bot X)),
    c, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (max_le (min_le_left ..) t0) (B.rank_nonneg X)) h.pos.le

end Holder

lemma Sun.visible_of_holder {I : Type} {M : Machine I} {v : Viewer M} {c : Sun M} {U : UFrame I}
    (h : ∀ i, Holder (v.lamp i)) (k : ∀ᶠ i in U.f, (h i).Valid)
    {t δ : ℝ} (t0 : 0 ≤ t) (d : ∀ᶠ i in U.f, t / (h i).width ≤ δ)
    (a : ∀ᶠ i in U.f, ∀ X, c.acts v i X = ((h i).alpha t).app _) :
    c.Visible v U δ := by
  refine ⟨fun i => (h i).alpha t,?_⟩
  filter_upwards [k,d,a] with i k d a X
  exact ⟨a X,(k.cost_alpha_le t0 X).trans (mul_le_mul_of_nonneg_right d ((M.bench i).rank_nonneg X))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
