module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Calibration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stabilization on grids

Abstract calibration argument. A change of one or both parameters of
a cell (bins and depth) to integer multiples costs `≤ C/r` if parameters
changed were already `≥ r^6`. The hypothesis also allows for logarithmic
factors in other estimates via polynomial bounds required on parameters.
Then cells with parameters at least `r^6` agree to `8C/r`.

The point is that the two parameters are **independent**. If, say,
the depth is already gigantic but not especially composite, we may need
to start comparison via an even larger common multiple. Thus we telescope
from the larger scale down, changing parameters that are large enough,
and pay a sum of errors controlled by the smaller scale.

This results in calibration for arbitrary grids rather than just
adapted ones, using only comparisons when the smoothing is supported.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open Filter Topology

namespace Calibration

def den : Option Scale → ℕ+
  | none => 1
  | some s => s.d * s.q

structure Increment (q : ℕ+) (r : ℝ) (i j : ℕ+) : Prop where
  support : q ∣ i
  dvd : i ∣ j
  large : i = j ∨ r ^ 6 ≤ i.val
  bound : q = 1 → j.val ≤ (128 * r ^ 6) ^ 2

/-- Condition for a cell comparison. -/
structure Step (q : ℕ+) (r : ℝ) (c c' : Cell) : Prop where
  one : 1 ≤ r
  bins : Increment 1 r c.bins c'.bins
  depth : Increment q r c.depth c'.depth


structure Stable (q : ℕ+) (C : ℝ) (f : Cell → ℝ) : Prop where
  nonneg : 0 ≤ C
  le {r c c'} : Step q r c c' → |f c' - f c| ≤ C / r

variable {q : ℕ+} {C r : ℝ} {f : Cell → ℝ}

private def trim (q : ℕ+) (t : ℝ) (i : ℕ+) : ℕ+ :=
  if t ≤ i.val then ⟨⌊t⌋₊ + 1, Nat.succ_pos _⟩ * q else i

private lemma trimmed {t s : ℝ} {i : ℕ+}
    (ht : 1 ≤ t) (st : s ≤ t) (big : s ≤ i.val) (d : q ∣ i) :
    q ∣ trim q t i ∧ s ≤ (trim q t i).val ∧ (q = 1 → (trim q t i).val ≤ 2 * t) := by
  unfold trim
  split_ifs with e
  · refine ⟨dvd_mul_left .., st.trans ?_, fun h => ?_⟩
    · erw [PNat.mul_coe, Nat.cast_mul]
      change t ≤ (↑(⌊t⌋₊ + 1) : ℝ) * ↑q.val
      push_cast
      have hq : (1 : ℝ) ≤ q.val := by exact_mod_cast q.pos
      refine (Nat.lt_floor_add_one t).le.trans ?_
      exact le_mul_of_one_le_right (by positivity) hq
    · erw [h, mul_one]
      change (↑(⌊t⌋₊ + 1) : ℝ) ≤ 2 * t
      push_cast
      linarith [Nat.floor_le (show 0 ≤ t by linarith)]
  · exact ⟨d, big, fun _ => by linarith⟩

private lemma common {i : ℕ+} (d : q ∣ i) (hr : 1 ≤ r) :
    ∃ j, Increment q r (trim q (r ^ 6) i) j ∧ Increment q r (trim q ((2 * r) ^ 6) i) j := by
  rw [mul_pow, show (2:ℝ) ^ 6=64 by norm_num]
  have p : 1 ≤ r ^ 6 := one_le_pow₀ hr
  rcases lt_or_ge (i.val : ℝ) (r ^ 6) with h|h
  · have h' : (i.val : ℝ) < 64 * r ^ 6 := by linarith
    simp only [trim, ite_eq_right h.not_ge, ite_eq_right h'.not_ge, and_self]
    exact ⟨i, d, dvd_refl _, .inl rfl, fun _ => by nlinarith⟩
  obtain ⟨d₁, s₁, b₁⟩ := trimmed p le_rfl h d
  obtain ⟨d₂, s₂, b₂⟩ := trimmed (t:=64 * r ^ 6) (by linarith) (by linarith) h d
  let i₁ := trim q (r ^ 6) i
  let i₂ := trim q (64 * r ^ 6) i
  have bd (hq : q=1) : (i₁ * i₂).val ≤ (128 * r ^ 6) ^ 2 := by
    rw [PNat.mul_coe, Nat.cast_mul, sq]
    gcongr
    · exact (b₁ hq).trans (by linarith)
    · exact (b₂ hq).trans (by linarith)
  exact ⟨i₁ * i₂, ⟨d₁, dvd_mul_right .., .inr s₁, bd⟩, d₂, dvd_mul_left .., .inr s₂, bd⟩

private def clip (q : ℕ+) (r : ℝ) (c : Cell) : Cell :=
  ⟨trim 1 (r ^ 6) c.bins, trim q (r ^ 6) c.depth⟩


variable {c c' : Cell}

private lemma telescope (h : Stable q C f) (d : q ∣ c.depth) (hr : 1 ≤ r) :
    |f c - f (clip q r c)| ≤ 4 * C / r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max c.bins.val c.depth.val - r)
  induction n generalizing r with
  | zero =>
    push_cast at hn
    have p : r ≤ r ^ 6 := le_self_pow₀ hr (by decide)
    obtain ⟨hb, hd⟩ := max_lt_iff.mp ((sub_neg.mp hn).trans_le p)
    simp only [clip, trim, ite_eq_right hb.not_ge, ite_eq_right hd.not_ge, sub_self, abs_zero]
    have := h.nonneg
    positivity
  | succ n ih =>
    have rec' := ih (r:=2 * r) (by linarith) (by push_cast at hn ⊢; linarith)
    obtain ⟨b, b₁, b₂⟩ := common (one_dvd c.bins) hr
    obtain ⟨j, j₁, j₂⟩ := common d hr
    have s₁ : Step q r (clip q r c) ⟨b, j⟩ := ⟨hr, b₁, j₁⟩
    have s₂ : Step q r (clip q (2 * r) c) ⟨b, j⟩ := ⟨hr, b₂, j₂⟩
    exact (abs_sub_le ..).trans ((add_le_add rec' ((abs_sub_le ..).trans (add_le_add
      ((abs_sub_comm ..).trans_le (h.le s₂)) (h.le s₁)))).trans (le_of_eq (by ring)))


structure Big (q : ℕ+) (r : ℝ) (c : Cell) : Prop where
  support : q ∣ c.depth
  bins : r ^ 6 ≤ c.bins.val
  depth : r ^ 6 ≤ c.depth.val

lemma Stable.compare (h : Stable q C f) (hr : 1 ≤ r)
    (hc : Big q r c) (hc' : Big q r c') :
    |f c - f c'| ≤ 8 * C / r := by
  have e : clip q r c = clip q r c' := by
    simp only [clip, trim, ite_eq_left hc.bins, ite_eq_left hc.depth, ite_eq_left hc'.bins, ite_eq_left hc'.depth]
  have h₁ := telescope h hc.support hr
  have h₂ := telescope h hc'.support hr
  rw [e] at h₁
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le ..).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

lemma Big.one (d : q ∣ c.depth) : Big q 1 c := by
  constructor
  · exact d
  · rw [one_pow];exact_mod_cast c.bins.pos
  · rw [one_pow];exact_mod_cast c.depth.pos

lemma big_cells (u : Option Scale) (r : ℝ) :
    ∀ᶠ k in atTop, Big (den u) r (cells k u) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (r ^ 6)] with k hk
  let i : ℕ+ := ⟨k + 1, Nat.succ_pos _⟩
  have b : r ^ 6 ≤ (cells k u).bins.val := hk.trans (by exact_mod_cast Nat.le_succ k)
  have e : (cells k u).depth = i * den u := by cases u <;> rfl
  exact ⟨by rw [e]; apply dvd_mul_left, b, b.trans (by
    rw [e]; exact_mod_cast Nat.le_mul_of_pos_right _ (den u).pos)⟩

/-- Value of the limit, with rate of convergence. -/
structure Calibrated (u : Option Scale) (C : ℝ) (f : Cell → ℝ) (x : ℝ) : Prop where
  nonneg : 0 ≤ C
  le {r : ℝ} {c : Cell} : 1 ≤ r → Big (den u) r c → |f c - x| ≤ C / r

variable {u : Option Scale} {x : ℝ}

lemma Stable.exists_calibrated (h : Stable (den u) C f) :
    ∃ x, Calibrated u (8 * C) f x := by
  have lim : CauchySeq (fun k => f (cells k u)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨r, hr, e⟩ := ((eventually_ge_atTop (1:ℝ)).and
      ((tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun r => 8 * C / r) atTop (𝓝 0)).eventually_lt_const hε)).exists
    obtain ⟨k, hk⟩ := eventually_atTop.mp (big_cells u r)
    exact ⟨k, fun _ hm _ hn => (h.compare hr (hk _ hm) (hk _ hn)).trans_lt e⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete lim
  exact ⟨x, mul_nonneg (by norm_num) h.nonneg, fun {r c} hr hc =>
    le_of_tendsto ((tendsto_const_nhds.sub hx).abs)
      ((big_cells u r).mono (fun _ => h.compare hr hc))⟩


lemma Calibrated.tendsto {α : Type*} {l : Filter α} (h : Calibrated u C f x)
    (a : α → Cell) (ha : ∀ r, ∀ᶠ i in l, Big (den u) r (a i)) :
    Tendsto (fun i => f (a i)) l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, e⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun r => C / r) atTop (𝓝 0)).eventually_lt_const hε)).exists
  exact (ha r).mono (fun _ hi => (h.le hr hi).trans_lt e)

lemma Calibrated.lim (h : Calibrated u C f x) :
    Tendsto (fun k => f (cells k u)) atTop (𝓝 x) :=
  h.tendsto _ (big_cells u)

lemma Calibrated.estimate (h : Calibrated u C f x) {ε : ℝ} (hs : ε ≤ 1)
    (d : den u ∣ c.depth) (good : 1 ≤ ε * c.bins.val ∧ 1 ≤ ε * c.depth.val) :
    |f c - x| ≤ C * ε ^ (1 / 16 : ℝ) := by
  have p : 0 < ε := pos_of_mul_pos_left (one_pos.trans_le good.1) (by positivity)
  let r := (ε ^ (1 / 6:ℝ))⁻¹
  have hr : 1 ≤ r := (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one p.le hs (by norm_num))
  have e : r ^ 6 = ε⁻¹ := by
    unfold r; rw [inv_pow, ← Real.rpow_mul_natCast p.le]; norm_num
  have b : Big (den u) r c := by
    constructor
    · exact d
    · rw [e, ← one_div, div_le_iff₀' p]; exact good.1
    · rw [e, ← one_div, div_le_iff₀' p]; exact good.2
  refine (h.le hr b).trans ?_
  rw [div_eq_mul_inv, show r⁻¹ = _ from inv_inv _]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge p hs (by norm_num)) h.nonneg

end Calibration
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
