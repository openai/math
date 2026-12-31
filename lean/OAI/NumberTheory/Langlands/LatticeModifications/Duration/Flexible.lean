module
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-!
# Duration regimes

For prefix comparison on station widths `0 < w ≤ W`, it suffices
to take positive durations so that

`N * W/d → 0`

on each badge (`N` all-leaf count including scanner, `d` in price
time units: `D₀ = M² * d`). This ensures *aggregate* prefix
flatness. Of course this can always be arranged by taking long
enough durations (e.g. at least `peak * W`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open EN ArithmeticIntersections Arith Filter _root_.Topology

lemma card_small (u : TrimBits) :
    Tendsto (fun m => ((u.leaves m).card : ℝ) / m.peak) (comap Micro.M atTop) (𝓝 0) := by
  refine squeeze_zero (fun _ => by positivity) (g := fun m => 3 / m.M) ?_ ?_
  · intro m
    have lg : m.lg ≤ m.nu := le_self_pow₀ m.lg_gt.le (by decide)
    rw [Micro.peak, mul_comm, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ m.M_pos.le
    rw [div_le_iff₀ m.nu_pos]
    exact (Nat.cast_le.mpr (Finset.card_le_univ _)).trans
      (m.card_leaf_le.trans (by gcongr))
  · exact tendsto_const_nhds.div_atTop tendsto_comap

variable {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    (r : Station I l y) (A : Badges)

variable {U : UFrame I}

lemma micro_lim (hr : r.Valid U A) (b : A) :
    Tendsto (fun i => r.micro i b) U.f (comap Micro.M atTop) :=
  tendsto_comap_iff.mpr (hr.flight.big b b.2)


structure Flexible (U : UFrame I) (W : I → ℝ) (d : I → Badge → ℝ) : Prop where
  positive : ∀ᶠ i in U.f, ∀ b ∈ A, 0 < d i b
  ratio (b : A) : Tendsto (fun i =>
    (Fintype.card (r.micro i b).Leaf : ℝ) * (W i / d i b)) U.f (𝓝 0)

lemma count_small (hr : r.Valid U A) (b : A) :
    Tendsto (fun i => (Fintype.card (r.micro i b).Leaf : ℝ) / (r.micro i b).peak) U.f (𝓝 0) := by
  simpa only [Function.comp_def, TrimBits.top_leaves, Finset.card_univ] using!
    (card_small ⊤).comp (micro_lim r A hr b)

variable {r A} {W : I → ℝ} {d : I → Badge → ℝ}

lemma Long.flexible (h : Long r A W d) (hr : r.Valid U A) (hw : ∀ᶠ i in U.f, 0 < W i) :
    Flexible r A U W d := by
  have pos : ∀ᶠ i in U.f, ∀ b ∈ A, 0 < d i b :=
    hw.mono fun i hi b hb => (mul_pos (r.micro i b).peak_pos hi).trans_le (h i b hb)
  refine ⟨pos, fun b => squeeze_zero' ?_ ?_ (count_small r A hr b)⟩
  · filter_upwards [hw, pos] with i hi hp
    exact mul_nonneg (by positivity) (div_nonneg hi.le (hp b b.2).le)
  · filter_upwards [pos] with i hp
    rw [div_eq_mul_one_div _ (r.micro i b).peak]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (hp b b.2) (r.micro i b).peak_pos, one_mul, mul_comm]
    exact h i b b.2

namespace Flexible

lemma mono (h : Flexible r A U W d)
    {W' : I → ℝ} {d' : I → Badge → ℝ}
    (hw : ∀ᶠ i in U.f, 0 ≤ W' i ∧ W' i ≤ W i)
    (hd : ∀ᶠ i in U.f, ∀ b ∈ A, d i b ≤ d' i b) :
    Flexible r A U W' d' := by
  have pos : ∀ᶠ i in U.f, ∀ b ∈ A, 0 < d' i b := by
    filter_upwards [hd, h.positive] with _ k p b hb
    exact (p b hb).trans_le (k b hb)
  refine ⟨pos, fun b => squeeze_zero' ?_ ?_ (h.ratio b)⟩
  · filter_upwards [hw, pos] with _ k p
    exact mul_nonneg (by positivity) (div_nonneg k.1 (p b b.2).le)
  · filter_upwards [hw, hd, h.positive] with _ k l p
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (k.1.trans k.2) k.2 (p b b.2) (l b b.2))
      (by positivity)

lemma bare_ratio (h : Flexible r A U W d) (b : A) :
    Tendsto (fun i => W i / d i b) U.f (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp (h.ratio b))
  intro i
  rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by rw [Micro.card_leaf]; norm_cast; omega)

lemma ample (h : Flexible r A U W d) :
    ∀ᶠ i in U.f, ∀ b ∈ A, W i ≤ d i b := by
  have u : ∀ᶠ i in U.f, ∀ b : A, W i / d i b ≤ 1 :=
    eventually_all.mpr fun b => (h.bare_ratio b).eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [u, h.positive] with i hi hp b hb
  exact (div_le_one (hp b hb)).mp (hi ⟨b,hb⟩)

end Flexible
end OAI.NumberTheory.Langlands.LatticeModifications.Duration
