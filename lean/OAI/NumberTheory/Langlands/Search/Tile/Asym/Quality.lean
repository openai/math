module

public import OAI.NumberTheory.Langlands.Search.Tile.Plan
public import OAI.NumberTheory.Langlands.Search.Asymptotic

/-! Exponential error conditions for the Wald calculation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Filter Topology Wald
namespace Asym

variable {I : Type} (d : Setup I)
local notation "limF" => d.W.f
local notation "g" => d.g
local notation "N[" w "]" => d.n (w).2
local notation "b[" w "]" => (B N[w] : ℝ)
local notation "t[" w "]" => (T g N[w] : ℝ)
local notation "m[" w "]" => (M g N[w] : ℝ)

lemma decay {x : d.Ω → ℝ} {a : ℝ} (dx : d.Deg x a) {c : ℝ} (cp : 0 < c) :
    Tendsto (fun w => x w * Real.exp (-(b[w]^2) / c)) limF (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_gt a
  have hz : (1:ℝ) ≤ 100 * (g+1 : ℝ) := by linarith
  refine squeeze_zero' ?_ ?_ ((super_decay g k cp).comp d.W_n_top)
  · filter_upwards [dx.pos] with w hw
    exact mul_nonneg hw.le (Real.exp_pos _).le
  · filter_upwards [dx.le (d.degT.pow k) (hk.trans_le (le_mul_of_one_le_right
      (by positivity) hz))] with w hw
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

lemma tail_scan :
    ∀ᶠ w in limF, tailBase g N[w] ≤ pScan g N[w] 0 := by
  filter_upwards [d.W_n_top.eventually (pScan_bounds g),
    (d.degB.pow 10).le d.degT (by linarith)] with w h h'
  refine le_trans ?_ h.2.1
  rw [le_div_iff₀ (pow_pos (B_pos' _) _)]
  exact mul_le_mul_of_nonneg_left h' (tailBase_pos ..).le

lemma bins : ∀ᶠ w in limF, 2 < B N[w] := by
  filter_upwards [d.W_n_top.eventually (eventually_ge_atTop 2)] with w hw
  exact hw.trans_lt (n_lt_B _)

private lemma scan_error (z : ℝ) {c : ℝ} (cp : 0 < c) :
    ∀ᶠ w in limF, (1 + (Fintype.card (Win g N[w]) : ℝ)) *
      scanErr g N[w] z b[w] ≤ binMass g N[w] z * c := by
  have de := d.degConst (Real.exp_pos (-z))
  have dx := ((((d.degOne.add d.degWin).mul d.degWin).mul d.degTwo).mul de).mul d.degB
  have du := decay d dx (show (0:ℝ)<4 by norm_num)
  filter_upwards [du.eventually_lt (((pScan_ratio g z).comp d.W_n_top).mul_const c)
    (mul_pos (Real.exp_pos _) cp), bins d, tail_scan d] with w h hb ht
  have hc : (0:ℝ) < Fintype.card (Bin N[w]) := by
    rw [Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hb)
  rw [binMass, div_mul_eq_mul_div, le_div_iff₀ hc, scanErr,
    sub_eq_add_neg, Real.exp_add, ← neg_div]
  dsimp only [Function.comp_apply] at h
  have := tailBase_pos g N[w]
  have hp := this.trans_le ht
  rw [div_mul_eq_mul_div, lt_div_iff₀ hp] at h
  have c_le : (Fintype.card (Bin N[w]) : ℝ) ≤ b[w] := by
    rw [Fintype.card_fin]
    exact Nat.cast_le.mpr (Nat.sub_le ..)

  let r : ℝ := Fintype.card (Win g N[w])
  refine le_trans ?_ h.le
  calc
    _ ≤ (1+r) * (r * (2 * (pScan g N[w] 0 *
        (Real.exp (-z) * Real.exp (-(b[w]^2)/4))))) * b[w] := by unfold r; gcongr
    _ = _ := by unfold r; ring

lemma quality (k : ℕ) (z : ℝ) :
    ∀ᶠ w in limF, Quality g N[w] (eps k) z := by
  have he := eps_pos k
  have hs := survival_pos he (eps_one k)
  have hp : 0 < survival (eps k)^(g+1) * (eps k/2) := by positivity
  have t := decay d d.degOne (show (0:ℝ)<4 by norm_num)
  filter_upwards [scan_error d z hp, t.eventually (ge_mem_nhds hp), bins d,
    d.degB.le ((d.degConst he).mul d.degT) (by linarith)]
    with w q a hb ht
  exact ⟨he,eps_one _,hb,ht,by simpa using a, by rwa [mul_assoc (binMass ..)]⟩

lemma lane_card (g' n k : ℕ) :
    (Fintype.card (Lane g' n k) : ℝ) = k * (strata n * T g' n) := by
  simp [Lane, Θ, strata]

lemma degLane (k : ℕ) (hk : 0 < k) :
    d.Deg (fun w => Fintype.card (Lane g N[w] k)) (0 + (3 + 100 * (g+1 : ℝ))) := by
  simp_rw [lane_card]
  exact (d.degConst (Nat.cast_pos.mpr hk)).mul ((degStrata d).mul d.degT)

lemma null_err (k : ℕ) (hk : 0 < k) :
    ∀ᶠ w in limF, Run.nullErr g N[w] k ≤ eps k := by
  have da := d.degConst (show (0:ℝ) < g+1 by positivity)
  have t := decay d ((da.mul (degLane d k hk)).mul (d.degOne.add (d.degT.pow 2)))
    (show (0:ℝ)<2 by norm_num)
  filter_upwards [t.eventually (ge_mem_nhds (eps_pos k))] with w hw
  rw [Run.nullErr, turns, Fintype.card_prod, Fintype.card_fin, ← mul_assoc]
  push_cast
  exact hw

lemma tail_mass : ∀ᶠ w in limF, tailBase g N[w] ≤ (d.cfg w).mass := by
  filter_upwards [tail_scan d, eventually_all.mpr (fun a => d.degOne.le
    (d.degK a) (by split <;> linarith))] with w hw ha
  exact hw.trans (le_mul_of_one_le_right ((tailBase_pos ..).le.trans hw)
    (Finset.one_le_prod₀ fun i _ => ha i))

lemma mass_pos : ∀ᶠ w in limF, 0 < (d.cfg w).mass := by
  filter_upwards [tail_mass d] with w hw using (tailBase_pos ..).trans_le hw

end Asym
end OAI.NumberTheory.Langlands.Search.Tile
