module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Alarm
import OAI.Analysis.Langlands.Growth.Tropical

/-! # Parameters for a single alarm and conclusion -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open Real _root_.Filter Asymptotics

abbrev c : ℝ := 1/131072

private theorem calibrate (t : ℝ) : (exp (c*t)^2)^65536 = exp t := by
  rw [← exp_nat_mul, ← exp_nat_mul]
  congr 1
  norm_num [c]
  ring

private theorem eventual : ∀ᶠ t in atTop, t ≤ exp (c*t) := by
  filter_upwards [eventually_ge_atTop (2^40 : ℝ)] with t ht
  calc
    _ ≤ (c*t/2)^2 := by tropical [ht]
    _ ≤ (exp (c*t/2))^2 := by tropical [add_one_le_exp (c*t/2), ht]
    _ = _ := by rw [sq, ← exp_add, add_halves]

variable {d : Trial} {S : Finset Nat.Primes} {B C H W : ℝ}

private theorem slack (v : d.Valid S B) (hm : 1 ≤ d.m)
    (hH : 2^100 ≤ H) (hBH : B ≤ H) :
    2^60 * (d.lam / H^2) ≤ Code.gain d.Y d.m ∧ Code.gain d.Y d.m ≤ 1 := by
  rw [Code.gain, Code.log_size]
  have nn : 0 ≤ log (Nat.card d.Y) := log_nonneg (by exact_mod_cast Nat.card_pos)
  constructor
  · tropical unfold [Trial.lam] [hm, hH, hBH, nn, v.size, v.lam, log_k d.m]
  · have : 0 < log (k d.m) := by linarith [log_k d.m]
    rw [div_le_one (by positivity)]
    linarith

private theorem rounded {x : ℝ} (hx : 0 < x) :
    0 < ⌈x⌉₊ ∧ x ≤ ⌈x⌉₊ ∧ (⌈x⌉₊ : ℝ) ≤ x + 1 :=
  ⟨by positivity, Nat.le_ceil _, (Nat.ceil_lt_add_one hx.le).le⟩

private theorem bound {t0} (h : ∀ a : Alarm, a.S = S → a.d.t < t0)
    (v : d.Valid S B)
    (hn : 1 ≤ d.n) (hm : 1 ≤ d.m) (ht : 4 ≤ d.t) (hc : 1 ≤ C)
    (hH : 2^100 ≤ H) (hBH : B ≤ H) (loss : Code.loss (4*C) ≤ H)
    (late : t0 ≤ d.t) (budget : H^8 ≤ d.t) (tw : d.t ≤ W)
    (cal : (W^2)^65536 = exp d.t) (size : d.n ≤ W) (rd : d.logRoot ≤ W)
    (scale : (√d.m)⁻¹ ≤ (H^8)⁻¹ * |d.lam|)
    (width : d.δ ≤ (H^8)⁻¹ * |d.lam|)
    (few : mass d.failures ≤ (H^8)⁻¹ * |d.lam^2|) :
    mass (d.spikes C) ≤ W⁻¹ := by
  by_contra! spike
  have lam := v.lam.trans hBH
  have pos : 0 < d.lam := by tropical unfold [Trial.lam] [hn, hm]
  have n := rounded (x := H^3 / d.lam) (by tropical [pos, hH])
  have m := rounded (x := W) (by tropical [ht, tw])

  have gap := slack v hm hH hBH
  let a : Alarm := {
    S, B, C, d
    p := {
      R := W^2
      N := ⌈H^3 / d.lam⌉₊
      M := ⌈W⌉₊
      ε := d.lam / H^2
      g := Code.gain d.Y d.m
      large := by tropical [hH, budget, tw]
      count := n.1
      batches := m.1
      num := by tropical unfold [Trial.lam] [n.2, hH, budget, tw, hn, hm, size]
      cap := by tropical [m.2, hH, budget, tw]
      inv := by tropical [hH, pos, n.2]
      slack := gap.1
      unit := gap.2
    }
    valid := v
    rd := by tropical [rd, tw, ht]
    tLarge := ht
    radius := by tropical [hH, budget, tw]
    sq := pow_le_pow_left₀ (by linarith) tw 2
    calibrate := cal
    narrow := by tropical unfold [Schedule.a] [width, pos, lam, n.2, hH]
    gain := rfl
    mPos := by linarith
    cOne := hc
    lowLoss := by tropical unfold [Code.rate] [scale, pos, loss, hH, hm, log_k d.m]
    failures := by tropical [few, pos, hH]
    spike := (inv_anti₀ (by linarith) m.2.1).trans spike.le
  }
  exact (h a rfl).not_ge late

private theorem little {f g : ℕ → ℝ} (h : f =o[atTop] g) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, f i ≤ a * |g i| := by
  filter_upwards [h.bound ha] with i hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hi
  exact (le_abs_self _).trans hi

public theorem propagate (quiet : Quiet) : Claim := by
  intro d S B r C hC
  obtain ⟨t0, h⟩ := quiet S
  let H := max (2^100) (max B (Code.loss (4*C)))
  have hH : 2^100 ≤ H := le_max_left ..
  have e : 0 < (H^8)⁻¹ := by tropical [hH]
  have cp : 0 < c := by unfold c; norm_num
  refine ⟨c, cp, ?_⟩
  filter_upwards [r.valid, r.n.eventually (eventually_ge_atTop 1),
    r.m.eventually (eventually_ge_atTop 1), r.t.eventually (eventually_ge_atTop 4),
    r.t.eventually (eventually_ge_atTop t0), r.t.eventually (eventually_ge_atTop (H^8)),
    r.t.eventually eventual, r.mod_n c cp, r.mod_root c cp,
    little r.scale e, little r.width e, little r.few e] with
    i v hn hm ht late budget tw n rd scale width few
  rw [abs_of_nonneg (mass_nn _), neg_mul, Real.exp_neg]
  exact bound h v hn hm ht hC hH
    ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..))
    late budget tw (calibrate _) ((le_abs_self _).trans n) ((le_abs_self _).trans rd)
    scale width few

