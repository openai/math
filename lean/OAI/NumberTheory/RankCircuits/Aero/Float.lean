module

public import OAI.NumberTheory.RankCircuits.Aero.Dart

/-! # Two-ended transport -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm

variable (p : Rep S) (i : State S)


abbrev Socket (α : Type) := α → ℕ → ℕ → ℂ

/-- Endpoint matrix. -/
def endcap (u : α → β) (a s r t : ℝ) (F : Socket β) (x : α) (j p : Seat r t) :=
  if p.val ≤ j.val then F (u x) j.val p.val * glow (-s*a*j.val) else 0

def socket (u : α → β) (y a s r : ℝ) (F : Socket β) :=
  beam (mk i) (S.core y) 0 (endcap u a s r i.t F)

def wraps (u : α → β) (a d : ℝ) (g : ℝ → ℝ) (r t ε : ℝ) (F : Socket β) : Prop :=
  ∀ x (j p : ℕ), p ≤ j → (j:ℝ) ≤ r*t →
    ‖F (u x) j p‖ ≤ Real.exp (d*a*((j:ℝ)-p) + t*(g (j/t) + ε))


def spoolFee (a : ℝ) (g : ℝ → ℝ) (s r t : ℝ) :=
  if r = 0 then g 0 else s * span a t + expAvg a g


variable {a d ε : ℝ} {g : ℝ → ℝ}

lemma socketPay [Finite α] [Nonempty α] (u : α → β)
    (ha : 0 < a) (hd : 0 < d) (hg : Gauge g) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ x y : ℝ, dist x 0 = d → dist x y = s-d → ∀ r ≥ 0,
      ∀ p : Rep S, ∀ᶠ i in p.f, ∀ F, wraps u a d g r i.t ε F →
        Pay (socket i u y a s r F) (spoolFee a g s r i.t + 5*ε)
          (stamp (mk i) (S.core x) u) := by
  have t : Tendsto (fun s => s-d) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [t.eventually (mist_eventually ha hg),
      t.eventually ((shift_limit ha hg).eventually_le_const (lt_add_of_pos_right _ hε))]
    with s ok he x y hx hy r hr p
  filter_upwards [vent p _ (row_limit hr) u hε,
    fare_limit p (mistOK_zero ha hd) hr hε hx,
    fare_limit p ok hr hε hy] with i v front rear F hF
  let A (w : α) (j k : Seat r i.t) :=
    if k.val ≤ j.val then
      F (u w) j.val k.val * glow (-(d*a*((j.val:ℝ)-k.val)) - i.t*g (j.val/i.t)) else 0
  have kiosk := v.beam (S.core x) A
    (fun _ _ e => by unfold A; rw [e])
    (c:=ε) (by
      intro w j k; unfold A; split
      swap; · rw [norm_zero]; positivity
      rw [norm_mul,norm_glow]
      rename_i hk
      refine (mul_le_mul_of_nonneg_right (hF _ _ _ hk (seg_le (by positivity) _)) (by positivity)).trans_eq ?_
      rw [← Real.exp_add]
      congr 1; ring)
  refine ((Pay.trans (rear.double front A) kiosk).sub ?_).budget ?_
  · apply le_of_eq
    rw [socket]
    congr 1
    funext w j k
    unfold endcap tails tail A
    split
    · simp only [mul_assoc,glow_mul,Pi.zero_apply]
      congr 2; ring
    · simp
  · rw [spoolFee,charge,charge,shift_zero ha]
    split
    · rw [Pi.zero_apply]
      linarith
    · linarith

def Meld (u : α → β) (f : α → ℂ) (C : Socket α)
    (L : Socket β) (R : Socket α) : Prop :=
  ∀ x j k, cell (f x) j k =
    ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
      C x p q * L (u x) j p * R x k q


lemma capSum {n : ℕ} (j : Fin n) (f : ℕ → ℂ) :
    (∑ p : Fin n, if p.val ≤ j.val then f p.val else 0) =
      ∑ p ∈ Finset.range (j.val+1), f p := by
  rw [Fin.sum_univ_eq_sum_range (fun p => if p ≤ j.val then f p else 0),
    ← Finset.sum_filter]
  congr 1
  ext
  simp; omega


lemma Meld.cell {u : α → β} {f C L R} (h : Meld u f C L R)
    (x : α) (b : Band) (s : ℝ) {r t : ℝ} (j k : Seat r t) :
    weightCell (f x) b s j.val k.val =
      ∑ p, endcap u b.a s r t L x j p *
        ∑ q, C x p.val q.val * endcap id b.b s r t R x k q := by
  unfold weightCell
  rw [h]
  simp only [← capSum, endcap, Finset.sum_mul, ite_mul, zero_mul, id_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  split
  swap; · rfl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split
  · rw [mul_add,←glow_mul]
    simp only [mul_assoc]
    ring_nf
  · ring

def center (C : Socket α) (r : ℝ) :=
  kiosk (mk i) 0 (fun x (z : Row r i.t) => C x z.1.val z.2.val)

abbrev point (b : Band) (z : α → 𝓞 K) (s : ℝ) : Sensor K α :=
  ⟨b,z,0,s⟩


lemma Meld.dart {σ : Arch K} {z : α → 𝓞 K} {u : α → β} {C L R}
    (h : Meld u (fun x => σ (z x)) C L R) (b : Band) (s r : ℝ) :
    dart i σ (point b z s) r ≤ center i C r +
      (socket i u s b.a s r L + socket i id (-s) b.b s r R) := by
  let A := endcap u b.a s r i.t L
  let B (x) (j k : Seat r i.t) := C x j.val k.val
  let D x j k := endcap id b.b s r i.t R x k j
  have g := fuse (mk i) (S.core s) 0 (S.core (-s)) A
    (fun x j k => ∑ q, B x j q * D x q k)
  have l := fuse (mk i) 0 0 (S.core (-s)) B D
  rw [beam_kiosk,beam_swap _ _ _ D] at l
  rw [add_left_comm]
  refine le_trans ?_ (g.trans (add_le_add le_rfl l))
  unfold Warm.dart
  simp only [Sensor.plus,Sensor.minus,zero_add,zero_sub]
  apply le_of_eq
  congr 1
  funext x j k
  exact h.cell x b s j k


def tariff (b : Band) (g h : ℝ → ℝ) (s : ℝ) :=
  s * b.rate + (expAvg b.a g + expAvg b.b h)


lemma rate_pos (b : Band) : 0 < b.rate := by
  have := b.pos
  have := b.pos'
  refine Real.log_pos ((lt_div_iff₀ (by positivity)).mpr ?_)
  nlinarith [pow_pos (sub_pos.mpr b.lt) 2]


lemma rate_eq (b : Band) :
    b.rate = -Real.log b.a - Real.log b.b - 2*Real.log (reach b) := by
  have := b.pos
  have := b.pos'
  rw [Band.rate,reach,Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast; ring


lemma covers (b : Band) (g h : ℝ → ℝ) (z : α → 𝓞 K) :
    ∀ᶠ s in atTop, ∀ r t, spoolFee b.a g s r t + spoolFee b.b h s r t -
      rebate t (point b z s) r ≤ tariff b g h s := by
  filter_upwards [eventually_ge_atTop
    ((g 0+h 0-(expAvg b.a g + expAvg b.b h))/b.rate)] with s hs r t
  rw [spoolFee,spoolFee,rebate,tariff]
  split
  · rwa [sub_zero,←sub_le_iff_le_add, ← div_le_iff₀ (rate_pos b)]
  · rw [rate_eq]
    dsimp [span, ideal,point]
    exact le_of_eq (by ring)


def marks (d e : ℝ) (u : α → β) :=
  stamp (mk i) (S.core d) u + stamp (mk i) (S.core (-e)) id

lemma dispatch [Finite α] [Nonempty α] (σ : Arch K) (b : Band)
    (z : α → 𝓞 K) (u : α → β) {e : ℝ} (hd : 0 < d) (he : 0 < e) {h : ℝ → ℝ}
    (hg : Gauge g) (hh : Gauge h) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ r ≥ 0, ∀ p : Rep S, ∀ᶠ i in p.f, ∀ C L R,
      Meld u (fun x => σ (z x)) C L R →
      wraps u b.a d g r i.t ε L → wraps id b.b e h r i.t ε R →
      Pay (load i σ (point b z s) r) (tariff b g h s + 10*ε)
        (center i C r + marks i d e u) := by
  filter_upwards [socketPay (S:=S) u b.pos hd hg hε,
    socketPay (S:=S) (@id α) b.pos' he hh hε, covers b g h z,
    eventually_ge_atTop d,eventually_ge_atTop e] with s plus minus cov sd se r hr p
  filter_upwards [plus d s (by rw [Real.dist_eq,sub_zero,abs_of_pos hd])
      (by rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr sd)]) r hr p,
    minus (-e) (-s) (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos he])
      (by rw [Real.dist_eq,neg_sub_neg,abs_of_nonneg (sub_nonneg.mpr se)]) r hr p]
    with i plus minus C L R m hl hr
  have t := ((plus L hl).add (minus R hr)).before (center i C r)
  refine ((t.sub (m.dart i b s r)).adjust _).budget ?_
  linarith [cov r i.t]
