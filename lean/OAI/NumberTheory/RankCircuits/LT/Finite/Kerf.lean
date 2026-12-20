module

public import OAI.NumberTheory.RankCircuits.LT.Base.Rift
public import OAI.NumberTheory.RankCircuits.LT.Base.Good

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology

namespace Flight

open IsUltrametricDist
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes} (good : Good L p) {v : Spot K (some p)}
include good

lemma lt_of_good : t.d < p.val :=
  lt_of_le_of_lt (by rw [t.finrank]; exact Nat.le_mul_of_pos_left _ Module.finrank_pos)
    good.large

lemma norm_d_of_good (w : Spot L (some p)) : ‖(t.d : w.F)‖ = 1 := by
  rw [← map_natCast (algebraMap (Ground (some p)) w.F), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr
    ((p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt t.prime.pos (t.lt_of_good good))))

private lemma separates (w : Spot L (some p)) (s : w.F ≃+* w.F)
    (per : s ^ t.d = 1) (hne : s ≠ 1) (norm : ∀ x, ‖s x‖ = ‖x‖) :
    ∃ x, ‖x‖ = 1 ∧ ‖x - s x‖ = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, ‖x - s x‖ = 1 := by
    obtain ⟨x,hx⟩ := not_forall.mp (mt RingEquiv.ext hne)
    obtain ⟨n,en⟩ := good.norm_zpow w (sub_ne_zero.mpr (show x ≠ s x from Ne.symm hx))
    refine ⟨x / (p.val : w.F)^n, ?_⟩
    rw [map_div₀, map_zpow₀, map_natCast, ← sub_div, norm_div, norm_zpow, en,
      div_self (ne_of_gt (zpow_pos w.norm_p_pos _))]
  let y := x - s x
  refine ⟨y, hx, le_antisymm ?_ ?_⟩
  · rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le hx.le (by rw [norm_neg, norm]; exact hx.le))
  by_contra! hy
  have step (n : ℕ) : ‖x - (s^n) x - n * y‖ < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e :
          x - (s^(n+1)) x - n.succ * y =
            s (x - (s^n) x - n*y) + -(n * (y - s y)) := by
        rw [map_sub, map_mul, map_natCast, map_sub, Nat.cast_succ, pow_succ']
        change x - s ((s^n) x) - _ = _
        dsimp only [y]
        ring
      rw [e]
      refine (norm_add_le_max ..).trans_lt (max_lt (by rwa [norm]) ?_)
      rw [norm_neg, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _ _)) hy
  have := step t.d
  simp [per, y, t.norm_d_of_good good, hx] at this

lemma localJob_separates {w : Spot L (some p)} (h : w.under t.i = v) (hs : ¬ t.Split v)
    (i : ℕ) (hi : i ∈ Set.Ioo 0 t.d) :
    ∃ x : w.F, ‖x‖ = 1 ∧ ‖x - (t.localJob h hs)^[i] x‖ = 1 := by
  let s := t.localσ h hs
  have hp (j : ℕ) (x : w.F) :
      (t.localJob h hs)^[j] x = (s^j) x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact (t.localσ_apply h hs _).symm
  simp_rw [hp]
  have ord : orderOf s = t.d := t.localσ_order h hs
  apply t.separates good
  · rw [pow_right_comm, ← ord, pow_orderOf_eq_one, one_pow]
  · intro e
    exact Nat.not_dvd_of_pos_of_lt hi.1 hi.2 (ord ▸ orderOf_dvd_of_pow_eq_one e)
  · intro x
    rw [← hp]
    exact (Function.Semiconj.iterate_right
      (show Function.Semiconj norm (t.localJob h hs) id from fun _ => Spot.map_norm ..) i x).trans (by simp)

end Flight

end OAI.NumberTheory.RankCircuits.LT
