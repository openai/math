module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Flicker
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Keys.Keypad

/-!
# Turning a flicker into finite pitch costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

open Crystal.Singer

variable {X : C}

/-- Cost against one pitch. -/
structure Plucked (x : ℝ → Sb X) (u : ℝ) (p : Pitch) : Prop where
  anti : Antitone x
  cap (s) : rate (x s) ≤ u * p.atGap s
  diff {s t} : s ≤ t →
    rate ((x t).proj.push (x s)) ≤ u * (p.atGap s - p.atGap t)

namespace Keys.Scale

variable {q : Keys} {η : ℝ} (c : q.Scale η)

/-- Cost of flattening; candle shift ≤ `need*h` at fee h. -/
def pulls : ℕ :=
  ⌊(Fintype.card q.Key * (1+c.δ)) / (c.δ/3)⌋₊ + 1

def need : ℝ := 2 * c.pulls + 1

lemma need_pos : 0 < c.need := by unfold need; positivity

private lemma small (price : ℕ → q.Key → ℝ)
    (anti : Antitone price)
    (bound : ∀ n i, price n i ∈ Set.Icc 0 (1+c.δ)) :
    ∃ n < c.pulls, ∀ i, price n i - price (n+1) i ≤ c.δ/3 := by
  let f n := ∑ i, price n i
  have : ∃ n < c.pulls, f n - f (n+1) ≤ c.δ/3 := by
    by_contra! bad
    have b : (c.pulls:ℝ) * (c.δ/3) ≤ f 0 - f c.pulls := by
      have h := Finset.sum_le_sum (s := Finset.range c.pulls) fun i hi =>
        (bad i (Finset.mem_range.mp hi)).le
      simpa only [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
    have lo : 0 ≤ f c.pulls := Finset.sum_nonneg fun i _ => (bound _ i).1
    have hi : f 0 ≤ Fintype.card q.Key * (1+c.δ) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ => (bound 0 i).2
    have h : Fintype.card q.Key * (1+c.δ) < (c.pulls:ℝ)*(c.δ/3) := by
      rw [← div_lt_iff₀ (div_pos c.pos (by norm_num)), pulls, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    linarith
  obtain ⟨n, hn, pn⟩ := this
  refine ⟨n, hn, fun i => le_trans ?_ pn⟩
  unfold f
  rw [← Finset.sum_sub_distrib]
  exact Finset.single_le_sum
    (fun i _ => sub_nonneg.mpr (anti (Nat.le_succ n) i)) (Finset.mem_univ i)

lemma choose {T : Type*} {h : ℝ} (he : 0 ≤ η) (hh : 0 < h)
    (u : T → ℝ) (up : ∀ t, 0 < u t)
    (x : T → q.Key → Sb X) (anti : ∀ t, Antitone (x t))
    (a : T)
    (bound : flicker (x a q.root) h 0 / u a ≤ 1+c.δ)
    (alike : ∀ t i (s : ℝ), 0 ≤ s →
      |flicker (x t i) h s / u t - flicker (x a i) h s / u a| ≤ c.δ/3) :
    ∃ s ∈ Set.Icc 0 (c.need*h), ∃ p ∈ c.book,
      ∀ t, Plucked (fun g => crop h (dunk s (x t (q.press g)))) (η * u t) p := by
  let time (n : ℕ) := (n:ℝ) * (h+h)
  have pos (n) : 0 ≤ time n := by unfold time; positivity
  let price n i := flicker (x a i) h (time n) / u a
  have dec : Antitone price :=
    fun _ _ h i => div_le_div_of_nonneg_right
      (flicker_anti hh.le (pos _) (by unfold time; gcongr) _) (up a).le
  have anti' n : Antitone (price n) :=
    fun _ _ h => div_le_div_of_nonneg_right (flicker_mono hh.le (anti a h) _) (up a).le
  have rng n i : price n i ∈ Set.Icc 0 (1+c.δ) :=
    ⟨div_nonneg (flicker_nonneg hh.le _ _) (up a).le,
      (dec (Nat.zero_le n) i).trans ((anti' 0 (show q.root ≤ i from q.nonneg i.2)).trans
        (by simpa [price, time]))⟩
  obtain ⟨n, hn, small⟩ := c.small price dec rng
  obtain ⟨p, hp, fee, diff⟩ := c.trim (price n) (rng n) (anti' n)
  have lt : time n+h ≤ c.need*h := by
    have : (n:ℝ) * h ≤ c.pulls * h := by gcongr
    unfold time need
    linarith
  refine ⟨time n+h, ⟨add_nonneg (pos _) hh.le, lt⟩, p, hp, fun t => ⟨?_, fun g => ?_, ?_⟩⟩
  · exact fun _ _ h => crop_mono _ (dunk_mono _ (anti t (q.press_mono h)))
  · refine (flicker_rate hh (pos n) _).trans ?_
    rw [mul_right_comm, ← div_le_iff₀ (up t)]
    refine le_trans ?_ (fee g)
    unfold price
    linarith only [(abs_le.mp (alike t (q.press g) (time n) (pos n))).2, c.pos]
  · intro g j le
    rcases (q.press_mono le).eq_or_lt with eq|lt
    · have zero (x : Sb X) : x.proj.push x = ⊥ :=
        le_bot_iff.mp (Mor.push_le_iff.mpr (Sb.ker_proj _).ge)
      rw [eq, zero, rate_bot]
      exact mul_nonneg (mul_nonneg he (up t).le) (sub_nonneg.mpr (p.anti le))
    refine (flicker_cost hh (pos n) (anti t lt.le)).trans ?_
    rw [mul_right_comm, ← div_le_iff₀ (up t), sub_div,
      show time n+h+h = time (n+1) by unfold time; rw [Nat.cast_add, Nat.cast_one]; ring]
    refine le_trans ?_ (diff g j lt)
    have drop := small (q.press j)
    unfold price at drop ⊢
    linarith only [drop, (abs_le.mp (alike t (q.press g) _ (pos n))).2,
      (abs_le.mp (alike t (q.press j) _ (pos (n+1)))).1]

end Keys.Scale

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
