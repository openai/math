module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Pressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Large
public import OAI.NumberTheory.Langlands.Noise.Price
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas

/-! Station estimates for noise integration. Proof of habitat validity in `Habitat`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

lemma Seed.one_le (P : Seed) : 1 ≤ (P.d : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := P.ι)

lemma Seed.pos (P : Seed) : 0 < (P.d : ℝ) := zero_lt_one.trans_le P.one_le

namespace Station

variable (e : Station P)

/-- Bundle growth and noise hypotheses. Bath of size 0 here because
we only package estimates for scalar observations. -/
structure Healthy : Prop extends e.Fit where
  large : e.Large
  ready : P.Ready e.m
  noise : e.palette.Good 0
  fee : e.palette.GoodFee
  level (j) : j ≤ 3 → Noise.Level e.k j
  nt : Nontrivial e.W
  mass : Noise.mass P.K e.k ≤ e.M ^ 101
  dim : (P.d : ℝ) ≤ e.M
  eta : |P.η e.m| ≤ 0.1

lemma k_eq : (e.k : ℝ) = e.M ^ 100 := Nat.cast_pow ..

lemma k_rpow (r : ℝ) : (e.k : ℝ) ^ r = e.M ^ (100 * r) := by
  have : 0 ≤ e.M := Nat.cast_nonneg _
  rw [e.k_eq, Real.rpow_mul this]
  norm_num

lemma k_87 : (e.k : ℝ) ^ (0.87 : ℝ) = e.M ^ 87 := by
  rw [e.k_rpow]
  norm_num

lemma cap_le (h : e.Large) : Packet.cap e.m ≤ Noise.bound e.k := by
  rw [Packet.cap, Noise.bound, Real.exp_le_exp, k_87]
  exact h.pow_mono (by decide)

lemma den (h : e.Large) (u : P.Ready e.m) : Noise.Den e.k (P.D e.m) :=
  ⟨u.denom_pos, u.denom_le.trans (e.cap_le h)⟩

lemma coeff (h : e.Large) {d c} (u : P.Coeff e.m d c) :
    Noise.Coeff P.setup e.k (d * P.D e.m) c :=
  ⟨u.local_int, by rw [Nat.mul_comm d]; exact u.integral, fun σ => (u.arch σ).trans (e.cap_le h)⟩

lemma coeff_one (h : e.Large) {c} (u : P.Coeff e.m 1 c) :
    Noise.Coeff P.setup e.k (P.D e.m) c := by simpa using e.coeff h u

/-- Cool base scalar. More flexible than `scalar` for large times. -/
def cooled (j : ℕ) (t : ℝ) : e.gateState := EN.warm (e.scalar j 0) (-t)

/-- Display any passive gas. -/
abbrev showGas {A : Alphabet} : EN.State e.c.G A → e.g.S.Flag A := gas e.W e.c

namespace Healthy

variable {e} (h : e.Healthy)
include h

theorem physical : Noise.Physical e.c.G :=
  @Noise.physical _ h.valid.cone h.valid.hasSplit _ h.valid.hasRate

lemma temp_speed : temp e.W * Noise.speed e.c.G P.K e.k = 1 := by
  have := h.nt
  unfold Noise.speed
  rw [h.valid.hasRate, one_mul]
  exact inv_mul_cancel₀ (Real.sqrt_pos_of_pos (log_card_pos e.W)).ne'

lemma temp_sq_speed : temp e.W ^ 2 * Noise.speed e.c.G P.K e.k ^ 2 = 1 := by
  rw [← mul_pow, h.temp_speed, one_pow]

lemma gas_profile {ι : Type} [Fintype ι] (l : ι → ℕ) (Q) :
    dist (e.showGas (e.palette.profile e.c.G l Q)) 0 ≤ e.M ^ 101 * √(Fintype.card ι) := by
  rw [showGas, h.valid.dist_gas_zero]
  refine (mul_le_mul_of_nonneg_left (h.noise.dist_zero h.physical l Q)
    (temp_nonneg e.W)).trans ?_
  rw [← mul_assoc, h.temp_speed, one_mul]
  exact mul_le_mul_of_nonneg_right h.mass (Real.sqrt_nonneg _)

lemma gas_scalar (j) (t) :
    dist (e.showGas (e.scalar j t)) 0 ≤ e.M ^ 101 := by
  rw [showGas, scalar, Noise.Palette.scalar, h.valid.dist_gas_zero, EN.dist_push_zero,
    ← h.valid.dist_gas_zero e.W]
  exact (h.gas_profile _ _).trans (by simp)

lemma gas_cooled (j) (t) :
    dist (e.showGas (e.cooled j t)) 0 ≤ |t| + e.M ^ 101 := by
  refine (dist_triangle _ (e.showGas (e.scalar j 0)) _).trans
    (add_le_add ?_ (h.gas_scalar j 0))
  have hh := EN.dist_warm_warm_self (e.scalar j 0) (-t) 0
  rw [EN.warm_zero, sub_zero, abs_neg] at hh
  rw [cooled, showGas, h.valid.dist_gas, hh]
  change temp e.W * (|t| * Noise.speed _ _ _) ≤ |t|
  rw [mul_left_comm, h.temp_speed, mul_one]

lemma dial_error {j} (hj : j ≤ 3) {t} (ht : |t| ≤ e.M ^ 87) :
    dist (e.showGas (e.cooled j t)) (e.showGas (e.scalar j t)) ≤ Noise.loss e.k * |t| := by
  rw [← k_87] at ht
  have hh := h.noise.scalar_warm h.physical (h.level j hj)
    (t := 0) (by rw [abs_zero]; positivity) ht
  rw [zero_sub, abs_neg] at hh
  rw [showGas, h.valid.dist_gas]
  refine (mul_le_mul_of_nonneg_left hh (temp_nonneg e.W)).trans ?_
  rw [← mul_assoc, h.temp_speed, one_mul]

end Healthy
end Station

namespace Farm

open Analysis.Langlands

variable (f : Farm P U)

open _root_.Filter

lemma lim_M : Tendsto (fun i => (f i).M) U.f atTop := by
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have h := (huge_iff.mp f.huge n).le
  ultra at h
  filter_upwards [h] with i hi using hn.le.trans hi

lemma lim_m : Tendsto (fun i => (f i).m) U.f atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [f.lim_M.eventually (eventually_ge_atTop (n : ℝ))] with i h
  exact_mod_cast show (n : ℝ) ≤ (f i).m from h

lemma lim_k : Tendsto (fun i => (f i).k) U.f atTop :=
  (tendsto_pow_atTop (by decide : 100 ≠ 0)).comp f.lim_m

lemma lim_log : Tendsto (fun i => Real.log (f i).k) U.f atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp f.lim_k)

lemma lim_eta : Tendsto (fun i => P.η (f i).m) U.f (𝓝 0) :=
  P.valid.lim.comp f.lim_m

lemma lim_loss : Tendsto (fun i => Noise.loss (f i).k) U.f (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.02)).comp
    (tendsto_natCast_atTop_atTop.comp f.lim_k)

lemma large : ∀ᶠ i in U.f, (f i).Large := f.s.large

lemma ready : ∀ᶠ i in U.f, P.Ready (f i).m :=
  f.lim_m.eventually P.valid.ready

lemma den : ∀ᶠ i in U.f, Noise.Den (f i).k (P.D (f i).m) := by
  filter_upwards [f.large, f.ready] with i h u using (f i).den h u

lemma noise [Noise.Thermal] (n) : ∀ᶠ i in U.f, (f i).palette.Good n := by
  filter_upwards [f.lim_k.eventually (Noise.eventually_good P.setup n), f.den]
    with i h u using h _ u

lemma fee [Noise.ScalarPrices] : ∀ᶠ i in U.f, (f i).palette.GoodFee := by
  filter_upwards [f.lim_k.eventually (Noise.eventually_goodFee P.setup), f.den]
    with i h u using h _ u

/-- Fit including estimates. -/
structure Healthy : Prop extends f.Fit where
  ok : ∀ᶠ i in U.f, (f i).Healthy

end Farm

/-- Availability of estimates. -/
class Habitat : Prop where
  healthy {I : Type} {U : UFrame I} {P : Seed} {f : Farm P U} :
    f.Fit → f.Healthy

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
