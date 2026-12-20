module

public import OAI.NumberTheory.RankCircuits.Spectral.Basic
public import OAI.NumberTheory.RankCircuits.Spectral.Drop
import OAI.NumberTheory.RankCircuits.EC.Coin

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open EC

variable {E : Env}

namespace Spectral

variable {J : Job E}

lemma Fresh.twoWay {a : Z} (h : Fresh J a) (x : Grid J.d)
    (g : IsOfFinAddOrder (pr a)) :
    E.TwoWay ((J.k : ℝ)^4) (E.T.psi a x.up) :=
  J.psi_twoWay ((grid _).add_mem
    (grid_mono (J.d_dvd.trans J.main_dvd) x.up_mem)
    (E.grid_of_level h.1 g)) (mt (E.T.psi_eq_zero ..).mpr (h.nonzero x))

lemma Weft.blue (w : Weft J) (ga : IsOfFinAddOrder (pr w.a))
    (gb : IsOfFinAddOrder (pr w.b)) (gc : IsOfFinAddOrder (pr w.c))
    (gd : IsOfFinAddOrder (pr w.d)) :
    w.test.Blue := by
  intro x
  rw [incl_read]
  refine ((((w.hc.twoWay x gc).mul (w.hd.twoWay x gd)).mul
    ((E.twoWay_phase ..).pow 2)).div ((w.ha.twoWay x ga).mul (w.hb.twoWay x gb))).mono ?_
  have h : (100 : ℝ) ≤ J.k := by exact_mod_cast J.k_large
  apply le_trans _ (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ J.k) (by decide : 5 ≤ 100))
  nlinarith [show (0 : ℝ) ≤ (J.k : ℝ)^4 by positivity]

lemma basic_blue (J : Job E) (s : Bool) : (basic J s).Blue := by
  apply Weft.blue
  all_goals cases s <;>
    simp only [basicWeft, primary, Weft.neg, map_zsmul, map_neg, pr_up]
  all_goals first | exact J.b_tors.zsmul | exact J.b_tors.zsmul.neg

lemma basic_localizes_read (J : Job E) (s : Bool) {n} [NeZero n] (hn : n ∣ J.d) :
    E.T.Localizes 4 (fun x : Grid n =>
      J.incl ((basic J s).read ⟨_,grid_mono hn x.property⟩)) := by
  simp only [← Test.agree]
  exact basic_localizes J s hn

end Spectral

namespace EC.Job

variable (J : Job E) (x : Grid J.d)

private lemma zeta_drop : E.Clear ((J.k : ℝ)^64) (E.T.zeta (x + J.b)) :=
  (J.zeta_clear (J.small_grid_full (J.drop_input_grid x))).mono
    (pow_le_pow_right₀ (by exact_mod_cast J.k_pos) (by decide))

lemma drop_clear : E.Clear ((J.k : ℝ)^100) (J.incl (J.drop x)) :=
  J.clear_drop x (J.zeta_drop x)

lemma drop_test [PlaceAPI] {p : Nat.Primes} (hp : J.Test p) (v : FinEmb J.K p) :
    ‖v (J.drop x)‖ = 1 :=
  J.drop_unit x (J.zeta_drop x) hp v

lemma drop_inf (v : Arch J.K) : 1 ≤ ‖v (J.drop x)‖ :=
  J.drop_arch x (J.zeta_drop x) v

end EC.Job
end OAI.NumberTheory.RankCircuits
