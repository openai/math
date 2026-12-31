module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.ColorFlow

/-! # Uniform trajectory clock bounds -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

/-- Through this color radius a uniform upper bound, as large as desired. -/
public lemma eventually_tower {J : Type} [Finite J] (f : J → S.Dial → ℝ)
    (hf : ∀ j v, Continuous fun x => f j (S.dial x v)) (B : ℝ) :
    ∀ᶠ r : ℕ in Filter.atTop, ∀ j v x, ‖x‖ ≤ B → f j (S.dial x v) ≤ r := by
  simp only [Filter.eventually_all]
  intro j v
  obtain ⟨c,hc⟩ := ((isCompact_closedBall 0 B).image (hf j v)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt c
  exact (Filter.eventually_ge_atTop n).mono fun _ hr x hx =>
    (hc ⟨x,by simpa using hx,rfl⟩).trans (hn.le.trans (by exact_mod_cast hr))

variable (p : Nat.Primes)

lemma gap (r s u) :
    |(after p r u : ℝ) - after p s u| ≤ |r-s| / logP p + 1 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (logP_pos p), sub_mul,one_mul,
    sub_le_iff_le_add,← abs_of_pos (logP_pos p),← abs_mul,abs_of_pos (logP_pos p)]
  rw [abs_le]
  constructor
  · linarith [after_lt p r u,after_upper p s u, neg_le_abs (r-s)]
  · linarith [after_lt p s u,after_upper p r u, le_abs_self (r-s)]

variable {S}

def budget (b : Option S.clock.Aux) (d : S.Dial) :=
  ∑ t : S.Tooth b, d.mult t * (|d.time t - shutter| / logP p + 1)

lemma continuous_budget (b : Option S.clock.Aux) (v) :
    Continuous fun x => budget p b (S.dial x v) :=
  continuous_finsetSum _ fun _ _ => (S.continuous_mult ..).mul
    ((((S.continuous_time ..).sub continuous_const).abs.div_const _).add continuous_const)

lemma swing_budget (d : S.Dial) (b u) :
    |(d.swing b p u : ℝ)| ≤ budget p b d := by
  simp only [Dial.swing,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_sub]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ d.mult i)]
  exact mul_le_mul_of_nonneg_left (gap ..) (by positivity)

public structure Range (d : S.Dial) (r : ℕ) : Prop where
  one : 1 ≤ r
  swing (b u) : |d.swing b p u| ≤ r
  hour (b) : -(r:ℝ) ≤ d.zeroHour b
  time {b} (i : S.Tooth b) : -(r:ℝ) ≤ d.time i


public lemma range_bound (S : FieldSetup F) (p : Nat.Primes) (B : ℝ) :
    ∃ r : ℕ, ∀ {x}, ‖x‖ ≤ B → ∀ v, Range p (S.dial x v) r := by
  apply Filter.Eventually.exists (f := Filter.atTop)
  filter_upwards [Filter.eventually_ge_atTop 1,
    S.eventually_tower (budget p) (continuous_budget p) B,
    S.eventually_tower (fun b d => -d.zeroHour b)
      (fun _ _ => (S.continuous_zeroHour ..).neg) B,
    S.eventually_tower (fun (i : Σ b, S.Tooth b) d => -d.time i.2)
      (fun _ _ => (S.continuous_time ..).neg) B]
    with r hr hb hh ht x hx v
  refine ⟨hr, fun b u => ?_, fun b => by simpa using neg_le_neg (hh b v x hx),
    fun i => by simpa using neg_le_neg (ht ⟨_,i⟩ v x hx)⟩
  exact_mod_cast (swing_budget p (S.dial x v) b u).trans (hb b v x hx)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
