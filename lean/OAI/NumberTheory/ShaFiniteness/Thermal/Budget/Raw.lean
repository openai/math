module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Free

/-!
## The probed game compared to classical switch risk
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Bin
open MeasureTheory
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (b : Bin D)

def leftPrice (p : Param) (s z r : ℝ) := exp ((z - s*r)/ρ p)
def rightPrice (p : Param) (s z x : ℝ) := exp ((s*x - z)/θ p)

def classical (s z : ℝ) :=
  b.E fun w => min (leftPrice p s z (D.R w)) (rightPrice p s z (D.X w))

lemma classical_int (s) : Integrable (b.classical s) :=
  b.E.integrable fun _ => integrable_tent ..

lemma classical_integral (s) : (∫ z, b.classical s z) = b.free s := by
  change (∫ z, b.E (fun w => tent p (s * D.R w) (s * D.X w) z)) = _
  rw [b.E.integral (f := fun z w => tent p (s * D.R w) (s * D.X w) z)
    (fun w => integrable_tent ..)]
  exact b.E.congr fun w => by rw [integral_tent, mul_sub]

variable (n : ℕ)

/-- Probed game. -/
def test (s : ℝ) := (b.X.kick s (D.reg (b.j n))).game

variable {s c : ℝ}

lemma post_total (hs : 0 < s) (l) {k f} (h : D.Reads k (D.probe l) f) (z : ℝ) :
    exp (-α p l * z) * b.postM n l s (D.probe l) b.I.snd =
      b.m l b.I.snd * D.law k (fun w => exp (α p l * (s*f w - z))) := by
  have g := b.post_gate n l s (D.probe_cap l) (D.probe_lives l) D.base.top_mem
  rw [gate_top, h.mass (D.reads_top k) (α_ne p l) hs.le (D.probe_cap _)] at g
  rw [g, mul_left_comm, ← Read.mul]
  congr 1
  refine Read.congr _ fun w => ?_
  rw [one_mul, ← exp_add]
  ring_nf

lemma root_total (hs : 0 < s) (i : ι) (z) :
    D.law (some i) (fun w => leftPrice p s z (D.R w)) =
      (b.test n s).cost b.I z b.I.snd := by
  have g := b.post_total n hs none (D.reads_R (some i)) z
  rw [m_root, one_mul, α, neg_neg, one_div_mul_eq_div] at g
  rw [Game.cost_snd]
  refine (D.law _).congr ?_ |>.trans g.symm
  intro w
  unfold leftPrice
  ring_nf

lemma end_total (hs : 0 < s) (z) :
    b.E (fun w => rightPrice p s z (D.X w)) =
      (b.test n s).cost b.I z b.I.fst := by
  rw [E_run, Game.cost_fst, test, Lab.d_b, Finset.mul_expect]
  refine avg_congr fun i => ?_
  have g := b.post_total n hs (some i) (D.reads_X (some i)) z
  simp only [α, neg_mul, one_div_mul_eq_div] at g
  rw [neg_div]
  exact g.symm

lemma classical_snd (hs : 0 < s) (z) :
    b.classical s z ≤ (b.test n s).cost b.I z b.I.snd := by
  have g : b.classical s z ≤ b.E (fun w => leftPrice p s z (D.R w)) :=
    b.E.mono fun _ => min_le_left ..
  refine g.trans ?_
  simp_rw [E_run, b.root_total n hs, ← Finset.expect_mul]
  exact mul_le_of_le_one_left ((b.test n s).cost_nn _ _ b.I.snd_mem)
    (by simpa [Lab.d_b] using! b.btotal_le)

lemma classical_fst (hs : 0 < s) (z) :
    b.classical s z ≤ (b.test n s).cost b.I z b.I.fst := by
  rw [← b.end_total n hs]
  exact b.E.mono fun _ => min_le_right ..

/-- Shock at a common threshold. -/
def play (c z : ℝ) := b.shock n c (shift (D.probe none) (-z))
  (fun i => shift (D.probe (some i)) (-z))

lemma play_eq (hc : 0 < c) (z x) :
    b.play n c z x =
      ((b.test n (b.t*c)).cost b.I (b.t*c*z) x -
       (b.test n (b.t*c)).cost b.I (b.t*c*z) b.I.fst) / (K p * (b.t*c)) := by
  have u :=
    (show (𝔼 i, b.postM n (some i) (b.t*c) (D.probe (some i)) x) =
      (b.test n (b.t*c)).b x - (b.test n (b.t*c)).b b.I.fst from Finset.expect_sub_distrib ..)
  simp only [play, shock, b.post_shift n _ (mul_pos b.pos hc) (D.probe_cap _), α, neg_mul,
    one_div_mul_eq_div, mul_neg, neg_neg, ← Finset.mul_expect, u]
  rw [Game.cost, Game.cost, neg_div,
    show b.postM n none (b.t*c) (D.probe none) x =
      (b.test n (b.t*c)).a x - (b.test n (b.t*c)).a b.I.fst from rfl]
  ring

/-- Normalized call on classical prices (bottom excess). -/
def cash (s z : ℝ) :=
  b.E fun w => max ((rightPrice p s (s*z) (D.X w) - leftPrice p s (s*z) (D.R w)) /
    (K p * s)) 0

/-- Normalized excess at scaled threshold. -/
def excess (s z : ℝ) :=
  ((b.test n s).risk b.I (s*z) - b.classical s (s*z)) / (K p * s)

lemma cash_eq (hs : 0 < s) (z) :
    b.cash s z =
      ((b.test n s).cost b.I (s*z) b.I.fst - b.classical s (s*z)) / (K p * s) := by
  rw [← b.end_total n hs, classical, ← Read.sub, ← Read.div]
  refine b.E.congr fun w => ?_
  rw [← zero_div (K p*s), max_div_div_right (mul_pos (K_pos p) hs).le]
  rw [sub_inf, sub_self]

lemma excess_eq (hc : 0 < c) {z x}
    (h : (b.test n (b.t*c)).Opt b.I (b.t*c*z) x) :
    b.excess n (b.t*c) z = b.play n c z x + b.cash (b.t*c) z := by
  rw [excess, h.risk, b.play_eq n hc, b.cash_eq n (mul_pos b.pos hc), ← add_div,
    sub_add_sub_cancel]

lemma band_probe (hs : 0 < s) :
    (b.test n s).Band b.I (-(b.t^4)-s*M p) (s*M p) := by
  simpa using! b.band.perturb (b.X.near_kick hs.le (D.reg_bound (b.j n)))

lemma excess_tail (hs : 0 < s) (ht : b.t^4 ≤ s*M p) {z}
    (hz : z ∉ Set.Icc (-(2*M p)) (2*M p)) :
    0 ≤ b.excess n s z := by
  refine div_nonneg (sub_nonneg.mpr ?_) (mul_pos (K_pos p) hs).le
  rcases (show z < -(2*M p) ∨ 2*M p < z from
    (not_and_or.mp hz).imp not_le.mp not_le.mp) with h|h
  · have l : s*z ≤ -(b.t^4)-s*M p := by
      linear_combination s * h.le + ht
    exact (b.classical_snd n hs _).trans_eq ((b.band_probe n hs).low.lower l).risk.symm
  · have l : s*M p ≤ s*z := mul_le_mul_of_nonneg_left (by linarith [M_pos p]) hs.le
    exact (b.classical_fst n hs _).trans_eq ((b.band_probe n hs).high.higher l).risk.symm

lemma excess_int (hs : 0 < s) : Integrable (b.excess n s) :=
  ((((b.test n s).risk_int b.I).sub (b.classical_int s)).comp_mul_left' hs.ne').div_const _

lemma excess_integral (hs : 0 < s) :
    K p * (∫ z, b.excess n s z) =
      ((b.test n s).value b.I - b.free s) / s^2 := by
  unfold excess
  rw [integral_div, Measure.integral_comp_mul_left
        (fun z => (b.test n s).risk b.I z - b.classical s z) s,
    integral_sub ((b.test n s).risk_int _) (b.classical_int s),
    abs_of_pos (inv_pos.mpr hs), classical_integral, smul_eq_mul, Game.value]
  have := K_pos p
  field_simp

/-- Localized gain (cash plus excess, on the bounded window for the latter). -/
def gain (s : ℝ) :=
  (b.free s - 1) / s^2 + K p * ∫ z in Set.Icc (-(2*M p)) (2*M p), b.excess n s z

lemma gain_le (hs : 0 < s) (ht : b.t^4 ≤ s*M p) :
    b.gain n s ≤ ((b.test n s).value b.I - b.X.game.value b.I) / s^2 := by
  have h : (∫ z in Set.Icc (-(2*M p)) (2*M p), b.excess n s z) ≤ ∫ z, b.excess n s z :=
    LE.le.trans_eq (le_add_of_nonneg_right
      (setIntegral_nonneg measurableSet_Icc.compl fun _ hz => b.excess_tail n hs ht hz))
      (integral_add_compl measurableSet_Icc (b.excess_int n hs))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (K_pos p).le)).trans ?_
  rw [b.excess_integral n hs, ← add_div, add_comm, sub_add_sub_cancel]
  exact div_le_div_of_nonneg_right (sub_le_sub_left b.value_le _) (sq_nonneg _)

end OAI.NumberTheory.ShaFiniteness.Thermal.Bin
