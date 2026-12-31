module

public import OAI.NumberTheory.Langlands.Search.Tile.Asym.Quality

/-! Predicted search mass: finite batch counting and the two limits. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Filter Topology Wald

def fraction (g : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(z+eps k)) * (survival (eps k) * k * factor k)^(g+1) * (1-eps k)^2

private lemma formula {g n k : ℕ} {p : Cfg g n} (hp : 0 < p.c)
    (hb : 2 < B n) (h0 : 0 < pScan g n 0) (z : ℝ) :
    Kits.pot (dry p z k) / p.mass =
      (pScan g n (z + eps k) / pScan g n 0) *
        (∏ a, survival (eps k) * k * (stack p k a / bank p a)) * (1-eps k)^2 := by
  let W (a) : ℝ := Fintype.card (Lane g n k) * (stack p k a : ℝ)
  have card : (Fintype.card (dry p z k).Batch : ℝ) = Fintype.card (Bin n) * ∏ a, W a := by
    rw [Fintype.card_prod, Fintype.card_pi]
    push_cast
    refine congrArg _ (Finset.prod_congr rfl fun _ _ => ?_)
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; rfl
  have unit (a) : survival (eps k) * k * (stack p k a / bank p a) =
      survival (eps k) * W a / p.K a := by
    unfold W bank
    rw [Asym.lane_card, div_div_eq_mul_div]
    ring
  have b : (0:ℝ) < Fintype.card (Bin n) := by
    rw [Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hb)
  have : 0 < ∏ a, p.K a := Finset.prod_pos fun a _ => p.K_pos hp a
  simp_rw [unit]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Kits.pot, card, Run.batchMass, signalMass, binMass,
    Cfg.mass]
  dsimp only [dry]
  field_simp

namespace Asym
variable {I : Type} (d : Setup I)
local notation "limF" => d.W.f
local notation "g" => d.g
local notation "N[" w "]" => d.n (w).2
local notation "b[" w "]" => (B N[w] : ℝ)
local notation "t[" w "]" => (T g N[w] : ℝ)
local notation "m[" w "]" => (M g N[w] : ℝ)

lemma pot_lim (k : ℕ) (z : ℝ) :
    Tendsto (fun w => Kits.pot (dry (d.cfg w) z k) / (d.cfg w).mass) limF
      (𝓝 (fraction g z k)) := by
  have t := ((pScan_ratio g (z+eps k)).comp d.W_n_top).mul
    (tendsto_finsetProd Finset.univ
      (fun a _ => (stack_ratio d k a).const_mul (survival (eps k) * k)))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at t
  refine (t.mul_const ((1-eps k)^2)).congr' ?_
  filter_upwards [bins d, tail_scan d] with w h h'
  exact (formula d.c_pos h ((tailBase_pos ..).trans_le h') z).symm

end Asym

private lemma pad (c : ℝ) :
    Tendsto (fun k : ℕ => (k:ℝ)+c) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma eps_lim : Tendsto eps atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (pad 8)

private lemma survival_lim :
    Tendsto (fun k => survival (eps k) / eps k) atTop (𝓝 1) := by
  have t1 := eps_lim.const_sub 1
  rw [sub_zero] at t1
  have t2 := t1.mul (eps_lim.sub (eps_lim.pow 2)).neg.rexp
  rw [zero_pow (by decide), sub_self, neg_zero, Real.exp_zero, mul_one] at t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t2 t1 (fun k => ?_) (fun k => ?_)
  · dsimp only [Pi.mul_apply, Pi.neg_apply, Pi.sub_apply]
    rw [le_div_iff₀ (eps_pos k), survival]
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (eps k - eps k ^ 2))
      (Real.exp_pos (-(eps k - eps k ^ 2))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at e
    linarith only [e]
  · rw [div_le_iff₀ (eps_pos k), survival]
    linarith only [Real.add_one_le_exp (-(eps k - eps k ^ 2))]

lemma fraction_lim (g : ℕ) (z : ℝ) :
    Tendsto (fraction g z) atTop (𝓝 (Real.exp (-z))) := by
  have t : Tendsto (fun k => survival (eps k) * k * factor k) atTop (𝓝 1) := by
    have t := survival_lim.mul (((eps_lim.const_mul 7).const_sub 1).mul
      (((tendsto_const_nhds (x := 3)).div_atTop (pad 3)).const_sub 1))
    rw [mul_zero, sub_zero, one_mul, one_mul] at t
    refine t.congr fun k => ?_
    have := eps_pos k
    dsimp [factor, lo, wind]
    field_simp
    ring
  unfold fraction
  simpa only [add_zero, sub_zero, one_pow, mul_one] using
    (((eps_lim.const_add z).neg.rexp).mul (t.pow (g+1))).mul ((eps_lim.const_sub 1).pow 2)

end OAI.NumberTheory.Langlands.Search.Tile
