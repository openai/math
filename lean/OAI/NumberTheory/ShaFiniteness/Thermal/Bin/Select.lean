module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Budget

/-!
## Selecting near extremality in variance

Call a block high if its game value is at least exp((1/2+δ)B). Take
a high block near the supremal B; the moment bound leaves room in B.
It follows that the game value on any of the probe extensions cannot
grow faster than the target exponential.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Input
open OAI.NumberTheory.HeckeWeil.AR Real

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (D : Input p ι L)

private def high : Set ℝ :=
  {B | ∃ k, ∃ X : Lab p ι L, D.adm B k X.x ∧
        exp ((1/2 + δ p) * B) ≤ X.game.value ⊤}

variable [Nonempty ι] {B : ℝ} {k : ℕ} {X : Lab p ι L}

private lemma high_nonempty : (high D).Nonempty :=
  ⟨0, 0, 0, D.empty, by rw [Lab.zero_value, D.S.total_eq, mul_zero, exp_zero]⟩

private lemma cover (h : D.adm B k X.x) :
    ∃ Y, Lab.Covers Y X ∧ Y.game.value ⊤ ≤ exp (B/2 + p.P^2) := by
  obtain ⟨J,hJ,hc,hb⟩ := (D.data h).2.2.2
  obtain ⟨Y,hy,hv⟩ := X.exists_cover J hJ hc
  exact ⟨Y,hy,hv.trans hb⟩

private lemma high_bound (h : B ∈ high D) : B ≤ p.P ^ 2000 - 1 := by
  obtain ⟨k,X,ha,hv⟩ := h
  obtain ⟨Y,hy,hb⟩ := cover D ha
  have e := exp_le_exp.mp ((hv.trans (hy.value ⊤)).trans hb)
  have : δ p * B ≤ p.P ^ 2 := by linear_combination e
  money only [this]

lemma select (hN : p.P^95 ≤ log (N ι)) (t : ℝ) (ht : 0 < t) (ht' : t ≤ min D.eta (δ p)) :
    ∃ k, ∃ X Y : Lab p ι L, X.Supported (D.box k) ∧ Y.Covers X ∧
      ∀ j, k ≤ j → X.Pays Y (D.reg j) t ⊤ := by
  have hbdd : BddAbove (high D) := ⟨_, fun _ => high_bound D⟩
  obtain ⟨B,hB,near⟩ := exists_lt_of_lt_csSup (high_nonempty D)
    (sub_lt_self _ (pow_pos (mul_pos ht (scale_pos (steps p))) 2))
  have bound := high_bound D hB
  obtain ⟨k,X,ha,hv⟩ := hB
  obtain ⟨Y,hy,hb⟩ := cover D ha
  refine ⟨k,X,Y,(D.data ha).2.1,hy, fun j hj => ?_⟩
  have pw : Y.game.value ⊤ / N ι ^ θ p < δ p * X.game.value ⊤ := by
    have hm : exp (p.P^2) < δ p * N ι ^ θ p := by money only [hN, N_pos ι]
    have gx : exp (B/2) ≤ X.game.value ⊤ := by
      refine (exp_le_exp.mpr ?_).trans hv
      linear_combination mul_nonneg (δ_pos p).le (D.data ha).1
    rw [div_lt_iff₀ (rpow_pos_of_pos (N_pos ι) _), mul_right_comm]
    rw [exp_add, mul_comm] at hb
    exact hb.trans_lt (mul_lt_mul hm gx (exp_pos _) ((exp_pos _).trans hm).le)
  unfold Lab.Pays
  rw [show (1/2 + 3*δ p) * X.game.value ⊤ =
      (1/2 + 2*δ p) * X.game.value ⊤ + δ p * X.game.value ⊤ by ring]
  refine add_lt_add_of_le_of_lt (avg_le_const fun n => ?_) pw
  let s := t * scale n
  have hs : 0 < s := mul_pos ht (scale_pos _)
  have hs' : s ≤ t := mul_le_of_le_one_right ht.le (scale_le _)
  have hsd := hs'.trans (le_min_iff.mp ht').2
  have hw : D.adm (B + s^2) (j+1) (X.kick s (D.reg j)).x := by
    refine D.extend ha hj hs (hs'.trans (le_min_iff.mp ht').1) ?_
    have : s^2 ≤ 1 := by money only [hsd, hs]
    exact (add_le_add_right this B).trans (le_sub_iff_add_le.mp bound)
  have low : (X.kick s (D.reg j)).game.value ⊤ < exp ((1/2 + δ p) * (B + s^2)) := by
    by_contra! hh
    have e : B + s^2 ≤ sSup (high D) :=
      le_csSup hbdd ⟨_, X.kick s (D.reg j), hw, hh⟩
    refine (sub_lt_iff_lt_add.mp near).not_ge ((add_le_add_right ?_ B).trans e)
    exact pow_le_pow_left₀ (mul_pos ht (scale_pos _)).le
      (mul_le_mul_of_nonneg_left (scale_anti (Nat.lt_succ_iff.mp n.isLt)) ht.le) _
  rw [div_le_iff₀ (pow_pos hs _), sub_le_iff_le_add]
  refine low.le.trans ?_
  rw [mul_add, exp_add]
  refine (mul_le_mul hv (small_exp hs hsd) (exp_pos _).le (X.game.value_nn _)).trans ?_
  exact le_of_eq (by ring)

end OAI.NumberTheory.ShaFiniteness.Thermal.Input
