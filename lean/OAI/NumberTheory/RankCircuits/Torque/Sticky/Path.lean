module

public import OAI.NumberTheory.RankCircuits.Torque.Sticky.Soft

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sticky

open Bin Window Filter
open scoped Topology

structure Round where
  /-- Previous round count. -/
  k : ℝ
  /-- Clip. -/
  c : ℝ
  /-- Jitter. -/
  η : ℝ
  /-- Number of rounds. -/
  N : ℝ
  k_nn : 0 ≤ k
  c_pos : 0 < c
  many : k+1 ≤ N
  jitter : |η| ≤ 1

namespace Round

variable (q : Round)

lemma many' : 1 ≤ q.N := (le_add_of_nonneg_left q.k_nn).trans q.many
lemma N_pos : 0 < q.N := zero_lt_one.trans_le q.many'

/-- Layer coefficient. -/
def ramp (t : ℝ) := 2 * (q.k*q.c + t) / q.N

lemma ramp_nn {t} (ht : 0 ≤ t) : 0 ≤ q.ramp t := by
  have := q.k_nn; have := q.c_pos; have := q.N_pos
  unfold ramp
  positivity

lemma ramp_le {t} (ht : t ≤ q.c) : q.ramp t ≤ 2*q.c := by
  unfold ramp
  rw [div_le_iff₀ q.N_pos]
  have := q.c_pos
  linear_combination 2*ht + 2*q.c*q.many


lemma ramp_add (t h) : q.ramp (t+h) = q.ramp t + 2*h / q.N := by unfold ramp; ring

lemma ramp_sub (t u) : |q.ramp t - q.ramp u| ≤ 2*|t-u| := by
  conv_lhs => rw [show t = u+(t-u) by ring, ramp_add, add_sub_cancel_left]
  rw [abs_div, abs_of_pos q.N_pos, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_self (by positivity) q.many'

/-- Soft threshold level for within-batch slopes. -/
def θ (t : ℝ) : Bin → ℝ
  | main => t
  | store => q.k*q.c + t

lemma θ_ge (t i) : t ≤ q.θ t i := by
  cases i
  · exact le_rfl
  · exact le_add_of_nonneg_left (mul_nonneg q.k_nn q.c_pos.le)

/-- Fixing t and v, this card identifies the labels at velocity v. -/
def slice (t v : ℝ) : Card :=
  ⟨(fun
    | main => (q.k+3)*v - clip t v
    | store => q.k * clip q.c v + clip t v),
   fun i => soft (q.θ t i) (q.η*v)⟩

def path (t : ℝ) : Label := fun i v z => (q.slice t v).b i + (q.slice t v).m i*z

lemma path_main (t v z) : q.path t main v z =
    (q.k+3)*v - clip t v + soft t (q.η*v)*z := rfl

lemma path_store (t v z) : q.path t store v z =
    q.k*clip q.c v + clip t v + soft (q.k*q.c+t) (q.η*v)*z := rfl


lemma jitter_bound (v : ℝ) : |q.η*v| ≤ |v| := by
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg v) q.jitter

private lemma diff_bound (A B : Card) (i) {z : ℝ} (hz : |z| ≤ 1) :
    |(A.b i + A.m i*z) - (B.b i + B.m i*z)| ≤ |A.b i - B.b i| + |A.m i - B.m i| := by
  rw [add_sub_add_comm, ← sub_mul]
  apply (abs_add_le ..).trans
  apply add_le_add le_rfl
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hz

lemma tick_bound (t u i v) {z} (hz : |z| ≤ 1) :
    |q.path t i v z - q.path u i v z| ≤ 2*|t-u| := by
  apply (diff_bound _ _ _ hz).trans
  rw [two_mul]
  apply add_le_add
  · cases i
    · dsimp [slice]
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
      exact clip_sub_left_le ..
    · dsimp [slice]
      rw [add_sub_add_left_eq_sub]
      exact clip_sub_left_le ..
  · apply (soft_sub_left ..).trans
    have h : q.θ t i - q.θ u i = t-u := by cases i <;> simp [θ]
    rw [h]

def lip := q.k+6

lemma lip_pos : 0 < q.lip := add_pos_of_nonneg_of_pos q.k_nn (by norm_num)


lemma lip_bound (t i v w) {z} (hz : |z| ≤ 1) :
    |q.path t i v z - q.path t i w z| ≤ q.lip*|v-w| := by
  apply (diff_bound _ _ _ hz).trans
  have := q.k_nn
  rw [show q.lip = q.k+3+1+2 by unfold lip; ring, add_mul]
  apply add_le_add
  · rw [add_mul, one_mul]
    cases i
    · dsimp [slice]
      rw [sub_sub_sub_comm, ← mul_sub]
      apply (abs_sub ..).trans
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q.k+3)]
      exact add_le_add le_rfl (clip_sub_le ..)
    · dsimp [slice]
      rw [add_sub_add_comm, ← mul_sub]
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_of_nonneg q.k_nn]
      apply add_le_add _ (clip_sub_le ..)
      exact mul_le_mul (by linarith) (clip_sub_le ..) (abs_nonneg _) (by positivity)
  · apply (soft_sub ..).trans
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (q.jitter_bound _) (by norm_num)

/-- Strand through velocity v: affine in running velocity w
with any common slope k, and any offset r. -/
def strand (k r t v : ℝ) := (q.slice t v).lift (r-k*v)

def line (k r t v : ℝ) := (q.strand k r t v).stripe k

lemma line_eq (k r t v i w z) :
    q.line k r t v i w z = q.path t i v z + r + k*(w-v) := by
  simp only [line, strand, Card.lift, Card.stripe, path]; ring

def direction {s} (hs : IsSign s) (t v : ℝ) : Dir :=
  ⟨aim s t v, fun i => aim s (q.θ t i) (q.η*v), aim_sign hs .., fun _ => aim_sign hs ..⟩


lemma strand_tilt (k r t v s h) :
    ((q.strand k r t v).pulse s t h).b main - ((q.strand k r t v).pulse s t h).b store =
      v + 2*soft t v + q.k*soft q.c v + s*(t+2*h) := by
  dsimp [strand, Card.lift, Card.pulse, slice, bump, soft]
  ring

lemma tilt_gap {s} (hs : IsSign s) {t} (ht : 0 ≤ t) (lt : t ≤ q.c) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 2*(|soft t v| + h) ≤
      aim s t v * (v + 2*soft t v + q.k*soft q.c v + s*(t+2*h)) := by
  rcases le_or_gt |v| t with u|u
  · filter_upwards with h
    rw [soft_eq u, soft_eq (u.trans lt), aim_eq s u, abs_zero]
    rcases hs with rfl|rfl <;> linarith [abs_le.mp u]
  apply eventually_walk
  · fun_prop
  · fun_prop
  have z : -1 ≤ aim s t v * s := by
    apply (abs_le.mp _).1
    rw [abs_mul, (aim_sign hs ..).abs, hs.abs, one_mul]
  linear_combination u - aim_v ht u s - 2*aim_soft ht le_rfl s v -
    q.k*aim_soft ht lt s v + t*z + (mul_nonneg q.k_nn (abs_nonneg (soft q.c v)))


lemma strand_sorted {s} (hs : IsSign s) {t} (ht : 0 ≤ t) (lt : t ≤ q.c) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k r, ((q.strand k r t v).pulse s t h).Sorted (q.direction hs t v) h := by
  have sl (i) := aim_slope (ht.trans (q.θ_ge t i)) (q.η*v) hs
  filter_upwards [self_mem_nhdsWithin, sl main, sl store, q.tilt_gap hs ht lt v]
    with h (hp : 0 < h) p r f k b
  constructor
  · rw [q.strand_tilt]
    have bound i : |soft (q.θ t i) (q.η*v) + s*h| ≤ |soft t v| + h := by
      apply (abs_add_le ..).trans
      rw [abs_mul, hs.abs, one_mul, abs_of_pos hp]
      exact add_le_add (abs_soft_mono ht (q.θ_ge ..) (q.jitter_bound v)) le_rfl
    rw [two_mul] at f
    exact (add_le_add (bound main) (bound store)).trans f
  · rintro (_|_)
    · exact p
    · exact r

def leg (k r t v h : ℝ) {s} (hs : IsSign s) :=
  (q.strand k r t v).kick s t h (q.direction hs t v)

lemma leg_slope {t} (ht : 0 ≤ t) (v i) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k r,
      ((q.leg k r t v h (Or.inl rfl)).m i + (q.leg k r t v h (Or.inr rfl)).m i)/2 =
        (q.strand k r (t+h) v).m i := by
  filter_upwards [aim_tick (ht.trans (q.θ_ge t i)) (q.η*v)] with h e k r
  simp only [leg, Card.m_kick, direction, strand, slice, Card.lift]
  rw [show q.θ (t+h) i = q.θ t i + h by cases i <;> simp [θ, add_assoc], e]
  ring

lemma leg_b {t} (ht : 0 ≤ t) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k r i,
      ((q.leg k r t v h (Or.inl rfl)).b i + (q.leg k r t v h (Or.inr rfl)).b i)/2 =
        (q.strand k r (t+h) v).b i := by
  filter_upwards [aim_tick ht v] with h e k r i
  unfold soft at e
  cases i <;> simp only [leg, Card.b_kick, Dir.b, direction, strand, slice, Card.lift]
  · linear_combination -e
  · linear_combination e

/-- The key midpoint computation on strands. -/
lemma tick {t} (ht : 0 ≤ t) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k r,
      halfSum ((q.leg k r t v h (Or.inl rfl)).stripe k)
        ((q.leg k r t v h (Or.inr rfl)).stripe k) =
      q.line k r (t+h) v := by
  filter_upwards [q.leg_slope ht v main, q.leg_slope ht v store, q.leg_b ht v] with h p u b k r
  funext i w z
  simp only [halfSum, Card.stripe, line]
  rw [← b]
  cases i
  · rw [← p]; ring
  · rw [← u]; ring

end Round
end OAI.NumberTheory.RankCircuits.Sticky
