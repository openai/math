module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Data.Fintype.BigOperators
public import OAI.NumberTheory.Langlands.ConeDefs
import OAI.NumberTheory.Langlands.CAT0ParallelSet
import Mathlib.Tactic.LinearCombination

/-!
# One-stage dispersion gap

An abstract CAT cone calculation. Witnessing transport by greedy cone additions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

@[expose] public section

variable {X I : Type*} [MetricSpace X] [Zero X]

def pile (v : I → X) (l : List I) :=
  l.foldr (fun i a => coneAdd (v i) a) 0

theorem pile_nil (v : I → X) : pile v [] = 0 := rfl

theorem pile_cons (v : I → X) (i : I) (l : List I) :
    pile v (i::l) = coneAdd (v i) (pile v l) := rfl

def spread (F : X) (v : I → X) (l : List I) : ℝ :=
  dist (pile v l) (dilate l.length F)

def slit (F N x : X) : ℝ :=
  -(pairing x F + pairing x N)

/-- Witness to initial constraint. -/
def Taut (N : X) (B : ℝ) (v : I → X) : Prop :=
  ∃ f : X → ℝ,
    (∀ x y, f x + f y ≤ f (coneAdd x y)) ∧
    (∀ x r, 0 ≤ r → f (dilate r x) = r * f x) ∧
    (∀ x, f x ≤ B * dist x 0) ∧
    ∀ i, 1/2 ≤ f (v i) + f N

/-- End frame. `m^2` lanes. -/
structure Slack {m : ℕ} (F N : X) (v : Fin (m^2) → X) : Prop where
  gap (i) : slit F N (v i) ≤ 1/m
  near (i) : dist (v i) F ≤ 2
  sum (x : X) : ∑ i, pairing (coneAdd (v i) N) x ≤ 2 * m * dist x 0

variable [CAT0Cone X]

theorem dist_pile (v w : I → X) {e : ℝ} (h : ∀ i, dist (v i) (w i) ≤ e) (l : List I) :
    dist (pile v l) (pile w l) ≤ l.length * e := by
  induction l with
  | nil => simp [pile_nil]
  | cons i l ih =>
    rw [pile_cons, pile_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm _ e]
    exact (dist_coneAdd_le ..).trans (add_le_add (h i) ih)

theorem pile_const (F : X) (l : List I) :
    pile (fun _ => F) l = dilate l.length F := by
  induction l with
  | nil => simp [pile_nil]
  | cons i l ih =>
    rw [pile_cons, ih, coneAdd_comm, List.length_cons, Nat.cast_add, Nat.cast_one]
    simpa using coneAdd_flow 0 F (Nat.cast_nonneg l.length) zero_le_one

end

variable {X I : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] {F N : X} {m : ℕ}

lemma proxy (opp : ConeOpposite F N) (A : X) :
    dist (coneAdd A N) 0 ≤ dist A F := by
  rw [← opp.add_eq]
  exact (dist_coneAdd_le ..).trans (by simp)

lemma lower (opp : ConeOpposite F N) {B : ℝ} (hB : 1 ≤ B) (v : I → X) (h : Taut N B v) (l : List I) :
    (l.length : ℝ)/2 ≤ B * spread F v l := by
  obtain ⟨f, add, dil, bound, base⟩ := h
  have h : (l.length : ℝ)/2 ≤ f (pile v l) + l.length * f N := by
    induction l with
    | nil => simpa [pile_nil] using (dil N _ (le_refl 0)).ge
    | cons i l ih =>
      rw [pile_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linear_combination ih + base i + add (v i) (pile v l)
  rw [← dil N _ (by positivity)] at h
  exact ((h.trans (add ..)).trans (bound _)).trans
    (mul_le_mul_of_nonneg_left (proxy (opp.smul _) _) (zero_le_one.trans hB))

/-- Recursion avoiding exact cancellation along the axis. -/
lemma recur (opp : ConeOpposite F N) {r : ℝ} (hr : 0 ≤ r) (V A : X) :
    dist (coneAdd V A) (dilate (r+1) F) ^ 2 ≤
      dist A (dilate r F) ^ 2 + dist V F ^ 2 +
      2 * (pairing (coneAdd V N) (coneAdd A (dilate r N)) + slit F N A + r * slit F N V) := by
  have h := pairing_coneAdd_ge A (dilate r N) (coneAdd V N)
  rw [pairing_dilate _ _ hr, pairing_comm A, pairing_comm N,
    pairing_comm (coneAdd A _)] at h
  rw [dist_sq_eq, dist_sq_eq A, dist_sq_eq V, dist_dilate_zero _ (by positivity),
    dist_dilate_zero _ hr, pairing_dilate_right _ _ (by positivity),
    pairing_dilate_right _ _ hr, ← pairing_self, pairing_coneAdd_self, slit, slit]
  linear_combination
    2 * (r+1) * pairing_coneAdd_ge V A F + 2 * h
    + 2 * pairing_coneAdd_ge V N A + 2*r * pairing_coneAdd_ge V N N
    + 2*r * opp.pairing_self_eq + pairing_self A + pairing_self V - 2*r * pairing_self F
    - 2 * pairing_comm N A

lemma greedy (opp : ConeOpposite F N) (v : Fin (m^2) → X)
    (h : Slack F N v) (hm : 0 < (m : ℝ)) (n : ℕ) (hn : n ≤ m) :
    ∃ l : List (Fin (m^2)), l.length = n ∧ spread F v l ^ 2 ≤ 16*n ∧
      slit F N (pile v l) ≤ n / (m:ℝ) := by
  induction n with
  | zero => exact ⟨[], rfl, by simp [spread, pile_nil], by simp [pile_nil, slit]⟩
  | succ n ih =>
    have le := (Nat.le_succ _).trans hn
    have le' : (n : ℝ) ≤ m := by exact_mod_cast le
    obtain ⟨l, rfl, cost, gap⟩ := ih le
    let x := coneAdd (pile v l) (dilate l.length N)
    have bound : dist x 0 ≤ m*2 := (proxy (opp.smul _) _).trans (by
      rw [← pile_const F l]
      exact (dist_pile _ _ h.near l).trans (by gcongr))
    obtain ⟨i, fee⟩ : ∃ i, pairing (coneAdd (v i) N) x ≤ 4 := by
      by_contra! bad
      have nm : 0 < m := by exact_mod_cast hm
      have : Nonempty (Fin (m^2)) := ⟨⟨0, by positivity⟩⟩
      have lt := (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => bad i)).trans_le
        (h.sum x)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at lt
      exact lt.not_ge (by linear_combination 2 * (m:ℝ) * bound)
    refine ⟨i::l, rfl, ?_, ?_⟩
    · rw [spread, pile_cons, List.length_cons]
      push_cast
      apply (recur opp (by positivity) _ _).trans
      have q := sq_le_sq' (show -(2:ℝ) ≤ dist (v i) F by simpa using
        ((by norm_num : -(2:ℝ) ≤ 0).trans dist_nonneg)) (h.near i)
      have u := (div_le_one hm).mpr le'
      unfold x at fee
      unfold spread at cost
      linear_combination cost + q + 2 * fee + 2 * gap + 2 * (l.length:ℝ) * h.gap i + 4 * u
    · rw [pile_cons, Nat.cast_add, Nat.cast_one, slit]
      have g := h.gap i
      unfold slit at g gap
      linear_combination gap + g + pairing_coneAdd_ge (v i) (pile v l) F +
        pairing_coneAdd_ge (v i) (pile v l) N

public theorem no_transfer (opp : ConeOpposite F N) {B : ℝ} (hB : 1 ≤ B)
    (big : 1000 * B^2 < m) (v w : Fin (m^2) → X)
    (start : Taut N B v) (stop : Slack F N w)
    (transfer : ∀ l : List (Fin (m^2)), l.length = m → spread F v l ≤ spread F w l + 1) :
    False := by
  have hm : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) big
  have hp := zero_le_one.trans hB
  obtain ⟨l, len, cost, _⟩ := greedy opp w stop hm m le_rfl
  have d := (lower opp hB v start l).trans (mul_le_mul_of_nonneg_left (transfer l len) hp)
  rw [len] at d
  have d2 := pow_le_pow_left₀ (by positivity) d 2
  have sq : (spread F w l + 1)^2 ≤ 34*m := by
    nlinarith only [cost, big, hB, sq_nonneg (spread F w l - 1)]
  apply (show (34*4:ℝ)*B^2 < m from lt_of_le_of_lt (by gcongr; norm_num) big).not_ge
  apply le_of_mul_le_mul_left _ hm
  linear_combination 4 * d2 + 4 * B^2 * sq

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
