module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trek
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole

/-!
# Relocating to a strict frame
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith TorsionLength
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}

public section

lemma close_of_strict (t : L.transverse.Tariff)
    {A B : L.H.Bundle} {i} (h : A.StrictIso B i) :
    ∃ c, L.transverse.Within (A.form.reframe i) B.form (.refl _) c := by
  have w : L.transverse.Within A.form B.form i _ :=
    ⟨L.transverse.pole_lt_top.mp (by
      rw [L.transverse.pole_eq h.hom.rat]
      exact ENNReal.ofReal_lt_top), le_refl _⟩
  have r := Within.of_reframe t (show A.form.reframe i = _ from rfl)
  have m := Within.trans t r.symm w
  rw [show i.symm.trans i = .refl _ from IsoA.ext i.inv_hom] at m
  exact ⟨_, m⟩

variable [Spot B.R] [L.WindowDepth]

theorem Move.relocate {A C X : L.H.Bundle} {i j p e b}
    (h : L.Move A C p e b) (t : L.transverse.Tariff)
    (hi : A.StrictIso X i) (hj : C.StrictIso X j) :
    ∃ g, L.Trail X X (p-e) g.hom ∧ L.Trail X X (-p-e) g.inv ∧
      L.transverse.Within (A.form.reframe i) (C.form.reframe j) g b := by
  obtain ⟨ha,k,hk⟩ := h
  have ci := Within.of_reframe t (show A.form.reframe i = _ from rfl)
  have cj := Within.of_reframe t (show C.form.reframe j = _ from rfl)
  refine ⟨i.symm.trans (k.trans j), ?_, ?_, ?_⟩
  · simpa only [add_zero,zero_add] using!
      (trail_of_strict hi.inv).seq (hk.hom.seq (trail_of_strict hj.hom))
  · simpa only [zero_add,add_zero] using!
      ((trail_of_strict hj.inv).seq hk.inv).seq (trail_of_strict hi.hom)
  · simpa only [add_zero,zero_add] using
      Within.trans t ci.symm (Within.trans t (hk.within ha) cj)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
