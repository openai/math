module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! Recovering square length from increments on a mesh. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mesh
open Finset Filter
open scoped Topology

def step (s : ℝ) (n : ℕ) := s / n

def rise (s : ℝ) (n : ℕ) (f : ℝ → ℝ) (i : ℕ) :=
  f (((i : ℝ)+1)*step s n) - f (i*step s n)

/-- Normalized to recover s times square length. -/
def energy (s : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  ∑ i ∈ range n, n * (rise s n f i)^2

def Tight (s M : ℝ) (f : ℝ → ℝ) (H : ℝ) : Prop :=
  f 0 = 0 ∧ ∀ n : ℕ, 0 < n → |energy s n f - s*H| ≤ s^2 * M^2 / n

variable {s M H : ℝ} {f : ℝ → ℝ}

theorem sum_rise (hz : f 0 = 0) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range n, rise s n f i = f s := by
  have h : (n:ℝ)*step s n = s := mul_div_cancel₀ _ (by positivity)
  simpa only [rise,Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, hz, h, sub_zero] using
    sum_range_sub (fun i => f (i*step s n)) n

theorem low (hz : f 0 = 0) {n : ℕ} (hn : 0 < n) :
    (f s)^2 ≤ energy s n f := by
  rw [energy, ← mul_sum, ← sum_rise hz hn]
  simpa using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (rise s n f)

theorem Tight.limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {g : ι → ℝ → ℝ} {h : ι → ℝ}
    (tight : ∀ i, Tight s M (g i) (h i))
    (hg : ∀ x, Tendsto (fun i => g i x) l (𝓝 (f x))) (hh : Tendsto h l (𝓝 H)) :
    Tight s M f H := by
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (hg 0) tendsto_const_nhds
    (Eventually.of_forall fun i => (tight i).1), fun n hn => ?_⟩
  have e : Tendsto (fun i => energy s n (g i)) l (𝓝 (energy s n f)) :=
    tendsto_finsetSum _ fun _ _ => (((hg _).sub (hg _)).pow 2).const_mul _
  exact le_of_tendsto' ((e.sub (hh.const_mul s)).abs) fun i => (tight i).2 n hn

/-- secants bounded by endpoint slopes -/
def Envelope (f d : ℝ → ℝ) : Prop :=
  ∀ {x y}, 0 ≤ x → x ≤ y →
    (y-x) * d y ≤ f y - f x ∧ f y - f x ≤ (y-x) * d x

theorem tight_of_envelope (hs : 0 ≤ s)
    (g d : ℝ → ℝ) (d0 : d 0 ≤ M) (dn : ∀ x, 0 ≤ d x)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : Envelope f d) (hg : Envelope g (fun x => d x ^ 2)) :
    Tight s M f (g s) := by
  refine ⟨hf0, fun n hn => ?_⟩
  have nn : 0 ≤ (n:ℝ) := by positivity
  let c := step s n
  have cn : 0 ≤ c := div_nonneg hs nn
  have nc : ↑n*c = s := mul_div_cancel₀ _ (by positivity)
  rw [energy, ← sum_rise hg0 hn, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  let k (i : ℕ) := s*c*d (i*c)^2
  apply le_trans (b := ∑ i ∈ range n, (k i - k (i+1)))
  · refine sum_le_sum fun i _ => ?_
    let x := i*c; let y := ((i:ℝ)+1)*c
    have dif : y-x = c := by unfold x y; ring
    have xn : 0 ≤ x := by unfold x; positivity
    have xy : x ≤ y := sub_nonneg.mp (dif.symm ▸ cn)
    have fxy := hf xn xy
    have gxy := hg xn xy
    rw [dif] at fxy gxy
    have eq (z : ℝ) : ↑n*(c*d z)^2 = s*c*d z^2 := by rw [← nc]; ring
    have lo := mul_nonneg cn (dn y)
    unfold k; rw [Nat.cast_add, Nat.cast_one]
    change |↑n*(f y - f x)^2 - s*(g y - g x)| ≤ s*c*d x^2 - s*c*d y^2
    rw [abs_sub_le_iff]
    constructor
    · refine sub_le_sub ?_ ?_
      · rw [← eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lo.trans fxy.1) fxy.2 2) nn
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left gxy.1 hs
    · refine sub_le_sub ?_ ?_
      · rw [mul_assoc s c]; exact mul_le_mul_of_nonneg_left gxy.2 hs
      · rw [← eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo fxy.1 2) nn
  · rw [sum_range_sub']
    unfold k
    rw [Nat.cast_zero, zero_mul]
    apply (sub_le_self _ (by positivity)).trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dn _) d0 2) (mul_nonneg hs cn)).trans
    unfold c step
    exact le_of_eq (by ring)

theorem Envelope.resize {f d} (h : Envelope f d) {m : ℝ} (hm : 0 < m) :
    Envelope (fun x => f (m*x) / m) (fun x => d (m*x)) := by
  intro x y hx hxy
  rw [← sub_div, le_div_iff₀ hm, div_le_iff₀ hm]
  have v := h (mul_nonneg hm.le hx) (mul_le_mul_of_nonneg_left hxy hm.le)
  rw [mul_right_comm _ _ m, mul_right_comm (y-x) (d _) m, mul_comm (y-x), mul_sub]
  exact v

/-- A pointwise strict convexity certificate. -/
theorem Tight.cross (h : Tight s M f H) {g G} (k : Tight s M g G)
    {n : ℕ} (hn : 0 < n) :
    (f s - g s)^2 ≤ (s^2 * M^2 / n) * 2 + s * (H - G) -
      ∑ i ∈ range n, 2 * n * rise s n g i *
        (rise s n f i - rise s n g i) := by
  apply (low (f := f-g) (by simp [h.1, k.1]) hn).trans
  rw [le_sub_iff_add_le]
  have e :
      energy s n (f-g) + (∑ i ∈ range n, 2 * n * rise s n g i *
        (rise s n f i - rise s n g i)) = energy s n f - energy s n g := by
    rw [energy, energy, energy, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : rise s n (f-g) i = rise s n f i - rise s n g i := sub_sub_sub_comm ..
    rw [this]; ring
  rw [e]
  linarith [(abs_le.mp (h.2 n hn)).2, (abs_le.mp (k.2 n hn)).1]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mesh
