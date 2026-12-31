module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Arena
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner.Fold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

/-! # Energy increments -/

section
open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena
variable {p : Scale} (a : Arena p)

open Finset

def reward (s : Finset (Fin p.N)) (y : a.F) :=
  avg s (fun j => pairing y (a.x j))

def charge (y : a.F) :=
  univ.sup' univ_nonempty (fun j => cost p.b (a.lo j) y)

def energy (s) (y : a.F) :=
  2 * a.reward s y - dist y 0 ^ 2 - p.price * a.charge y

structure Win (s) (c : a.F) : Prop where
  band : Band p.b c
  nn : 0 ≤ a.energy s c
  best (y) : Band p.b y → a.energy s y ≤ a.energy s c + p.e 1000

theorem le_charge (j) (y) : cost p.b (a.lo j) y ≤ a.charge y :=
  Finset.le_sup' (f := fun k => cost p.b (a.lo k) y) (mem_univ j)

theorem charge_nonneg (y) : 0 ≤ a.charge y :=
  (cost_nonneg ..).trans (a.le_charge 0 y)

theorem charge_le {y} {b} (h : ∀ j, cost p.b (a.lo j) y ≤ b) : a.charge y ≤ b :=
  sup'_le _ _ fun _ _ => h _

theorem paid_nonneg (y) : 0 ≤ p.price * a.charge y :=
  mul_nonneg p.price_pos.le (a.charge_nonneg y)

theorem cheap [Panel.EvalAPI] {z} (hz : a.P.amp z ≤ p.R^3) :
    p.price * a.charge (a.trial z) ≤ p.e 4 :=
  (mul_le_mul_of_nonneg_left (a.charge_le (fun j => a.cost_trial j hz)) p.price_pos.le).trans
    (by tropical [p.large])

variable [Panel.BookAPI] [Panel.EvalAPI]

theorem reward_cap (s y) :
    a.reward s y ≤ dist y 0 * 2 :=
  avg_le (by positivity) fun j _ =>
    (abs_le.mp (abs_pairing_le ..)).2.trans
      (mul_le_mul_of_nonneg_left (a.x_norm j) dist_nonneg)

theorem partial_cap (s y) :
    a.energy s y ≤ 4 - p.price * a.charge y := by
  unfold energy
  linear_combination 2 * a.reward_cap s y + sq_nonneg (dist y 0 - 2)

variable {a} {c : a.F} {s : Finset (Fin p.N)}

theorem Win.norm (h : a.Win s c) : dist c 0 ≤ 4 := by
  have g := h.nn
  unfold energy at g
  nlinarith only [g, a.reward_cap s c, a.paid_nonneg c, sq_nonneg (dist c 0 - 4)]

theorem Win.cheaply (h : a.Win s c) : a.charge c ≤ p.e 190 := by
  have h' := sub_nonneg.mp (h.nn.trans (a.partial_cap s c))
  tropical [p.large, h']

variable (a)

theorem finish : p.g / 2 ≤ a.energy univ (a.trial a.w.v) := by
  have h : p.g - p.e 3 ≤ a.reward univ (a.trial a.w.v) := le_avg a.gain
  have loss : 2 * p.e 3 + p.e 4 ≤ p.g/2 := by tropical [p.large, p.eps, p.slack]
  unfold energy
  linear_combination 2 * h + a.trial_v + loss + a.cheap (a.amp_v.trans (by tropical [p.large]))

/-- The selected step and its center. -/
theorem step : ∃ i c, a.Win (Iic i) c ∧ p.g / 16 ≤ pairing c (a.x i) := by
  have fin : ∃ y, Band p.b y ∧ 3 * (p.g / 8) < a.energy univ y :=
    ⟨_, a.band_trial _, (show 3 * (p.g / 8) < p.g / 2 from by linarith [p.gp]).trans_le a.finish⟩
  have start (y) (_ : Band p.b y) : a.energy ∅ y ≤ 0 := by
    rw [energy, reward, avg_empty]
    linarith only [sq_nonneg (dist y 0), a.paid_nonneg y]
  have small : p.e 1000 ≤ p.g / 8 / p.N := by tropical [p.large, p.eps, p.slack, p.num, p.n]
  obtain ⟨i, c, hc, n, b, h⟩ := record (by linarith [p.gp]) (p.pos_e _) small start fin
    (fun s y _ => (a.partial_cap s y).trans (sub_le_self _ (a.paid_nonneg y)))
  refine ⟨i, c, ⟨hc, n, b⟩, ?_⟩
  unfold energy reward at h
  rw [← Iio_insert, avg_insert (by simp : i ∉ Iio i)] at h
  apply (div_le_div_iff_of_pos_right (by linarith [p.n] : (0:ℝ) < p.N)).mp
  linear_combination h / 2

end Arena
end

/-! # Strong comparison for the winner -/

section
open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena
variable {p : Scale} (a : Arena p)

open Finset

variable {s : Finset (Fin p.N)}

theorem concavity (c y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t) * a.energy s c + t * a.energy s y + t*(1-t)*dist c y ^ 2 ≤
      a.energy s (interp c y t) + p.price * (4*p.b*p.δ) := by
  have gain : (1-t)*a.reward s c + t*a.reward s y ≤ a.reward s (interp c y t) := by
    unfold reward
    rw [← avg_mul, ← avg_mul, ← avg_add]
    exact avg_mono fun _ _ => pairing_interp_ge _ _ _ ht ht'
  have fee : a.charge (interp c y t) ≤ (1-t)*a.charge c + t*a.charge y + 4*p.b*p.δ :=
    a.charge_le fun j =>
      (cost_inter (a.lo_ok j).fine c y ht ht').trans
        (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (a.le_charge j c) (sub_nonneg.mpr ht'))
          (mul_le_mul_of_nonneg_left (a.le_charge j y) ht)) le_rfl)
  unfold energy
  linear_combination 2*gain + dist_interp_sq_le c y 0 ht ht' +
    mul_le_mul_of_nonneg_left fee p.price_pos.le

variable {a} {c y : a.F}

theorem Win.variance (h : a.Win s c) (hy : Band p.b y) :
    a.energy s y + dist c y ^ 2 ≤ a.energy s c + p.e 300 := by
  have t := p.pos_e 400
  have t' : p.e 400 ≤ 1 := by tropical [p.large]
  have fee :
      p.e 1000 + p.price * (4*p.b*p.δ) + p.e 400 ^ 2 * dist c y ^ 2 ≤ p.e 400 * p.e 300 := by
    tropical [p.large, h.band.diam hy p.bp.le a.size, dist_nonneg (x := c) (y := y)]
  apply le_of_mul_le_mul_left _ t
  linear_combination a.concavity (s := s) c y t.le t' +
    h.best _ (h.band.inter hy t.le t') + fee

theorem Win.compare (h : a.Win s c) (hy : Band p.b y)
    (fee : ∀ j, cost p.b (a.lo j) y ≤ cost p.b (a.lo j) c + p.e 600)
    (zero : dist y 0 ^ 2 ≤ dist c 0 ^ 2 + p.e 600)
    (f : Fin p.N → ℝ)
    (moves : ∀ j ∈ s,
      dist y (a.x j)^2 ≤ dist c (a.x j)^2 + f j + p.e 600) :
    dist c y ^ 2 ≤ avg s f + p.e 290 := by
  have adj : 2 * (a.reward s c - a.reward s y) ≤
      avg s f + (dist c 0 ^ 2 + p.e 600 - dist y 0 ^ 2) := by
    unfold reward
    rw [← avg_sub, ← avg_mul]
    refine avg_cmp (sub_nonneg.mpr zero) fun j hj => ?_
    specialize moves j hj
    rw [dist_sq_eq y, dist_sq_eq c] at moves
    linear_combination moves
  have b : a.charge y ≤ a.charge c + p.e 600 :=
    a.charge_le fun j => (fee j).trans (add_le_add (a.le_charge j c) le_rfl)
  have v := h.variance hy
  unfold energy at v
  have : p.e 300 + p.e 600 + p.price * p.e 600 ≤ p.e 290 := by tropical [p.large]
  linear_combination adj + v + mul_le_mul_of_nonneg_left b p.price_pos.le + this

theorem Win.sign [Panel.BookAPI] [Panel.EvalAPI] (h : a.Win s c) :
    -p.e 2 ≤ pairing c (a.trial a.w.u) := by
  refine a.sign h.norm ?_
  rw [pairing_comm]
  have b : -(a.reward s (a.trial a.big)) ≤ p.e 3 := by
    rw [← neg_one_mul, reward, ← avg_mul]
    exact avg_le (p.pos_e _).le fun j _ => by linarith only [a.angle j]
  have v := h.variance (a.band_trial a.big)
  rw [dist_sq_eq, energy] at v
  have tiny : 2 * p.e 3 + p.e 4 + p.e 300 ≤ 1 := by tropical [p.large]
  linarith only [a.cheap a.big_amp, sq_nonneg (dist c 0), b, v, a.partial_cap s c,
    a.paid_nonneg c, tiny]

end Arena
end

/-! # Consensus by folding the winner -/

section
open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena

open WeightMonodromy

variable {p : Scale} (a : Arena p)

variable [Panel.EvalAPI]

theorem high_cost (i j) : cost p.b (a.hi i) (a.x j) ≤ p.e 900 := by
  refine (cost_refines p.bp.le p.δnn (a.right j i)).trans ?_
  refine (add_le_add (a.postLow j i).bound le_rfl).trans ?_
  tropical [p.large]

variable [Panel.BookAPI] {a} {s : Finset (Fin p.N)} {c : a.F}

/-- The winner can be represented simultaneously to high accuracy in
the edge layouts. No assumption it optimizes with this extra constraint. -/
theorem Win.proxy (h : a.Win s c) (j i) :
    ∃ u, Matches p.b (a.edge j i) c u (p.e 100) := by
  obtain ⟨y, hy, hd, he⟩ := exists_row_fold (a.hi_ok i).fine c
  have fee k : cost p.b (a.lo k) y ≤ cost p.b (a.lo k) c + p.e 600 := by
    refine (cost_refines p.bp.le p.δnn (a.left k i)).trans
      ((add_le_add (he (a.left k i) (a.right k i)) le_rfl).trans ?_)
    rw [add_assoc]
    exact add_le_add le_rfl (by tropical [p.large])
  have tiny x (hx : dist x 0 ≤ 2) (hx' : cost p.b (a.hi i) x ≤ p.e 900) :
      dist y x ^ 2 ≤ dist c x ^ 2 + p.e 600 := by
    have hc : dist c x ≤ 6 :=
      (dist_triangle ..).trans ((add_le_add h.norm ((dist_comm ..).le.trans hx)).trans (by norm_num))

    refine (pow_le_pow_left₀ dist_nonneg (hd x) 2).trans ?_
    rw [add_sq, add_assoc]
    refine add_le_add le_rfl ?_
    tropical [p.large, hx', hc, dist_nonneg (x := c) (y := x), cost_nonneg p.b (a.hi i) x]
  have win : dist c y ^ 2 ≤ p.e 290 := by
    have z := tiny 0 (by rw [dist_self]; norm_num)
      ((Matches.zero (a.hi_ok i).fine).bound.trans (by tropical [p.large]))
    have cmp := h.compare hy fee z (fun _ => 0)
      (fun k _ => by rw [add_zero]; exact tiny _ (a.x_norm k) (a.high_cost i k))
    simpa [avg] using cmp
  have close : dist y c ≤ p.e 140 := by
    rw [dist_comm]
    exact le_of_sq_le_sq (win.trans (by tropical [p.large])) (p.pos_e _).le
  obtain ⟨u, hu⟩ := LT.Corner.get p.bp.le (a.edge j i) y (p.pos_e 140)
  refine ⟨u, hu.move ?_⟩
  have bd := he (a.left j i) (a.right j i)
  refine (add_le_add (add_le_add bd le_rfl) close).trans ?_
  tropical [p.large, (a.le_charge j c).trans h.cheaply]

end Arena
end
