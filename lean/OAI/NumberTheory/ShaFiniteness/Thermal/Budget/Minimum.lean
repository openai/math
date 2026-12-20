module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Raw

/-!
## Passing test optimizers to the tangent

At any convergent thresholds the fresh-perturbation optimizers have
finite limiting charge (by comparison with the bottom cut). Thus
the limiting excess attains the minimum regret there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

omit [FlagTheory.{u}] in
private lemma limit_spread (p : Param) {B : Type*} {u : Filter B} {s z : B → ℝ} {t}
    (hs : Tendsto s u (𝓝 0)) (hp : ∀ b, 0 < s b) (hz : Tendsto z u (𝓝 t)) (x y : ℝ) :
    Tendsto (fun b =>
      (Bin.rightPrice p (s b) (s b*z b) x - Bin.leftPrice p (s b) (s b*z b) y) /
        (K p * s b)) u (𝓝 (ρ p*x + θ p*y - t)) := by
  rw [show ρ p*x + θ p*y - t = (ρ p * (x-t)) - (θ p * (t-y)) by
    linear_combination t * ρ_add_θ p]
  refine ((pulse_limit (K p) hs ((hz.const_sub x).const_mul (ρ p))).sub
    (pulse_limit (K p) hs ((hz.sub_const y).const_mul (θ p)))).congr fun b => ?_
  rw [pulse_div (K_pos p).ne' (hp b).ne', pulse_div (K_pos p).ne' (hp b).ne',
    ← sub_div, sub_sub_sub_cancel_right, mul_left_comm (s b) (ρ p), mul_left_comm (s b) (θ p),
    ← mul_assoc, K_ρ, ← mul_assoc (K p), K_θ]
  rw [one_div_mul_eq_div, one_div_mul_eq_div, mul_sub, mul_sub, Bin.leftPrice, Bin.rightPrice]

namespace Bin
variable (b : Bin D) (n : ℕ)

lemma exists_best (s z : ℝ) :
    ∃ x ∈ D.box (b.j (n+1)), (b.test n s).Opt b.I (s*z) x :=
  Lab.optimal _ ((b.supp (n+1)).kick (D.reg_supported (b.inc (Nat.lt_succ_self n))) s)
    (b.left _) (b.right _) _

def best (s z : ℝ) := (b.exists_best n s z).choose

lemma best_mem (s z) {k} (h : n < k) : b.best n s z ∈ D.box (b.j k) :=
  D.box_mono (b.inc.monotone h) (b.exists_best n s z).choose_spec.1

lemma best_opt (s z) : (b.test n s).Opt b.I (s*z) (b.best n s z) :=
  (b.exists_best n s z).choose_spec.2

lemma best_anti {s} (hs : 0 < s) : Antitone (b.best n s) := by
  intro z z' h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (b.best_opt n s z).antitone (b.best_opt n s z') (Lab.strict _ _)
    (mul_lt_mul_of_pos_left h hs)

lemma best_play {c} (hc : 0 < c) (z) {x} (hx : x ∈ b.I) :
    b.play n c z (b.best n (b.t*c) z) ≤ b.play n c z x := by
  rw [b.play_eq n hc, b.play_eq n hc, ← (b.best_opt ..).risk]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (Game.risk_le_cost _ _ _ hx) _)
    (mul_pos (K_pos p) (mul_pos b.pos hc)).le

lemma best_nonpos {c} (hc : 0 < c) (z) : b.play n c z (b.best n (b.t*c) z) ≤ 0 :=
  (b.best_play n hc z b.I.fst_mem).trans_eq (by rw [b.play_eq n hc, sub_self, zero_div])

def feePart (n : ℕ) (c z : ℝ) (x : L) (l : Option ι) :=
  b.reply n l (b.t*c) (shift (D.probe l) (-z)) x

lemma play_split {c} (hc : 0 < c) (z x) :
    b.play n c z x = b.charge x / c - θ p * b.feePart n c z x none -
      ρ p * (𝔼 i, b.feePart n c z x (some i)) :=
  b.shock_eq n hc ..

end Bin

namespace Frame
variable (r : Frame D) (n : ℕ) {c : ℝ}
  {z : Bin D → ℝ} {t : ℝ}

lemma lim_cash (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    Tendsto (fun b => b.cash (b.t*c) (z b)) r.u (𝓝 (r.call 1 t)) := by
  refine r.lim_E fun w => ?_
  rw [Input.switch, one_mul]
  exact (limit_spread p (r.lim_scale c) (fun b => mul_pos b.pos hc) hz ..).max tendsto_const_nhds

lemma best_finite (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    ∃ v, Tendsto (fun b => b.charge (b.best n (b.t*c) (z b))) r.u (𝓝 v) := by
  let x (b : Bin D) := b.best n (b.t*c) (z b)
  have hx (b) : x b ∈ b.I := (b.best_opt ..).mem
  have tf (l) : ∃ v, Tendsto (fun b => b.feePart n c (z b) (x b) l) r.u (𝓝 v) :=
    ⟨_, r.lim_shift n l hc (D.probe_cap _) hz.neg hx⟩
  choose v hv using tf
  refine converges_between (tendsto_const_nhds (x := 0))
    ((((hv none).const_mul (θ p)).add
      ((tendsto_avg fun i => hv (some i)).const_mul (ρ p))).mul_const c)
    fun b => ⟨b.charge_nn (hx b), (div_le_iff₀ hc).mp ?_⟩
  have g := b.best_nonpos n hc (z b)
  rwa [b.play_split n hc, sub_sub, sub_nonpos] at g

lemma lim_test (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) (x : r.Tan) :
    Tendsto (fun b => b.play n c (z b) (x.val b) + b.cash (b.t*c) (z b))
      r.u (𝓝 (r.Q n c 1 t x)) := by
  have h (l) : Tendsto (fun b => b.feePart n c (z b) (x.val b) l) r.u
      (𝓝 (r.P n l c x + (-t) * r.ν l x)) :=
    r.lim_shift n l hc (D.probe_cap _) hz.neg x.mem
  simp_rw [Bin.play_split _ _ hc]
  rw [Q, H_one]
  refine Tendsto.add ?_ (r.lim_cash hc hz)
  have g := (((r.lim_h x).div_const c).sub ((h none).const_mul (θ p))).sub
    ((tendsto_avg fun i => h (some i)).const_mul (ρ p))
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ν_avg] at g
  convert g using 2
  linear_combination -(t * r.ν none x) * ρ_add_θ p

def picked (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) : r.Tan where
  val b := b.best n (b.t*c) (z b)
  mem b := (b.best_opt ..).mem
  depth := (eventually_gt_atTop n).mono fun _ h b => b.best_mem n _ _ h
  finite := r.best_finite n hc hz

lemma picked_opt (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) (x : r.Tan) :
    r.Q n c 1 t (r.picked n hc hz) ≤ r.Q n c 1 t x :=
  le_of_tendsto_of_tendsto' (r.lim_test n hc hz _) (r.lim_test n hc hz x)
    fun b => add_le_add_left (b.best_play n hc _ (x.mem b)) _

/-- An antitone family of exact optimizers in the tangent. -/
def route (hc : 0 < c) (z : ℝ) :=
  r.picked n hc (tendsto_const_nhds (x := z))

lemma route_anti (hc : 0 < c) : Antitone (r.route n hc) :=
  fun _ _ h b => b.best_anti n (mul_pos b.pos hc) h

/-- Optimal regret. -/
def q (c z : ℝ) := ⨅ x, r.Q n c 1 z x

lemma q_picked (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    r.q n c t = r.Q n c 1 t (r.picked n hc hz) :=
  IsLeast.csInf_eq ⟨Set.mem_range_self _, by rintro _ ⟨x,rfl⟩; exact r.picked_opt n hc hz x⟩

lemma q_route (hc : 0 < c) (t) :
    r.q n c t = r.Q n c 1 t (r.route n hc t) :=
  r.q_picked n hc tendsto_const_nhds

lemma q_le (hc : 0 < c) (t x) : r.q n c t ≤ r.Q n c 1 t x := by
  rw [r.q_route n hc]
  exact r.picked_opt n hc _ _

lemma q_nn (hc : 0 < c) (t) : 0 ≤ r.q n c t := by
  rw [r.q_route n hc]
  exact r.Q_nn n hc one_pos ..

lemma q_lip (hc : 0 < c) (s t) :
    r.q n c s ≤ r.q n c t + 2 * |s - t| := by
  rw [r.q_route n hc t]
  exact (r.q_le n hc s _).trans (r.Q_lip ..)

lemma q_cont (hc : 0 < c) : Continuous (r.q n c) := by
  refine LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun s t => ?_)
  have h := r.q_lip n hc t s
  rw [abs_sub_comm] at h
  simp only [Real.dist_eq, abs_le, NNReal.coe_ofNat]
  constructor <;> linarith [r.q_lip n hc s t]

lemma lim_excess (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    Tendsto (fun b => b.excess n (b.t*c) (z b)) r.u (𝓝 (r.q n c t)) := by
  rw [r.q_picked n hc hz]
  refine (r.lim_test n hc hz (r.picked n hc hz)).congr fun b => ?_
  exact (b.excess_eq n hc (b.best_opt n _ _)).symm

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
