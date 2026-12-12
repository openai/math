module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pump
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pace
import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Growth
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Pigeonhole

/-!
# Concentration of loads

This is the potential descent of §i11 of paper 6. We state the impossibility
of any walk game with the following properties:

* Initial state (a monomial of bounded total mass).
* From each state, one can name a divisor (the result of stripping
  parameter dependence). It still has many heavy lanes.
* For any selection of n of those heavy lanes, there is a successor
  state, obtained from the divisor by rearranging the monomial within
  the selected lanes. It must satisfy a bias condition.
* We require these moves only within a bounded depth; with the scales
  used, that is already enough for a contradiction.

The `Walk` below uses predicates on monomials, so a state may
implicitly record additional information.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace Filter Topology
open Real (log)

variable {L : ℕ}

abbrev Mono (L : ℕ) := Vars L →₀ ℕ

section
variable (p : Pace L) (k : ℕ)

def threshold : ℝ := lam L ^ 2 * k * p.N

def heavy (β : Mono L) : Finset (Lane L) :=
  Finset.univ.filter fun l => threshold p k ≤ laneMass p.w β l

def Light (β : Mono L) : Prop :=
  (∑ l, laneMass p.w β l) ≤ (m L : ℝ)^2 * k * p.N

variable {n S : Type} [Fintype n]

structure Walk (ν : S → n → ℝ) (κ : ℝ)
    (W : ℕ → Mono L → Prop) : Prop where
  start : ∃ β, W 0 β ∧ Light p k β
  step (s) (hs : s < depth L) (α : Mono L) (hα : W s α) (ha : Light p k α) :
    ∃ β, β ≤ α ∧ L^3 < (heavy p k β).card ∧
      ∀ e : n ↪ Lane L, threshold p k ≤ blockMass e p.w β →
      ∃ γ u, W (s+1) γ ∧ SameGrade e β γ ∧
        charge e p.w (ν u) γ ≤ κ/2 * blockMass e p.w β

end

section
variable {p : Pace L} {k : ℕ} {α β : Mono L}

theorem threshold_pos (p : Pace L) (hk : 0 < k) : 0 < threshold p k := by
  have := p.N_pos
  have := lam_pos L
  unfold threshold
  positivity

theorem Light.mono (h : Light p k α) (hle : β ≤ α) : Light p k β :=
  (Finset.sum_le_sum fun l _ => laneMass_mono p.w hle l).trans h

theorem Light.grade {n : Type} [Fintype n] {e : n ↪ Lane L}
    (h : Light p k α) (hg : SameGrade e α β) : Light p k β := by
  refine le_of_eq_of_le ?_ h
  apply Eq.symm
  rw [sum_eq_block_add_off e, sum_eq_block_add_off e (laneMass p.w β)]
  exact congrArg₂ (· + ·) (hg.blockMass_eq p.w) (Finset.sum_congr rfl fun _ hl =>
    hg.laneMass_off p.w (by simpa [Set.mem_range] using hl))
end

namespace Walk

/-! ### Strict loss under biased redistribution

A weighted log tangent inequality. Suppose before redistribution
all the numbers c+x are between exp(−δ) M and M, with x ≥ c.
The redistributed y satisfies ⟨w, y⟩ ≤ 0 for a fixed slope vector w
of strictly positive sum. We sum the inequality
`log((c+y)/M) ≤ (1+tw)(c+y)/M − 1 − log(1+tw)`.
In aggregate the linear y term costs ≤ its value for w=0;
the linear c term costs at most t/2 times the sum of w; and
the last logarithmic discount saves more than that.
-/

variable {n S : Type} [Fintype n]

private theorem tangential (y : n → ℝ) (hy : ∀ i, 0 ≤ y i)
    {c M : ℝ} (hc : 0 < c) (hM : 2 * c ≤ M)
    (hs : ∑ i, (c + y i) ≤ (Fintype.card n : ℝ) * M)
    (w : n → ℝ) (hw : 0 ≤ ∑ i, w i)
    (hbias : ∑ i, w i * y i ≤ 0) (hpos : ∀ i, 0 < 1 + w i) :
    (∑ i, log (c + y i)) + ∑ i, log (1 + w i) ≤
      (Fintype.card n : ℝ) * log M + (∑ i, w i) / 2 := by
  have hm : 0 < M := by linarith
  rw [← Finset.sum_add_distrib]
  apply le_trans (Finset.sum_le_sum (g := fun i =>
    log M - 1 + ((c + y i) + w i * c + w i * y i) / M) ?_)
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← le_sub_iff_add_le', div_le_iff₀ hm]
    linarith only [hs, hbias, mul_le_mul_of_nonneg_left hM hw]
  · intro i _
    have h : 0 < c + y i := add_pos_of_pos_of_nonneg hc (hy i)
    have hz := Real.log_le_sub_one_of_pos (div_pos (mul_pos h (hpos i)) hm)
    rw [Real.log_div (mul_pos h (hpos i)).ne' hm.ne', Real.log_mul h.ne' (hpos i).ne'] at hz
    linear_combination hz

private theorem discount {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 + t * v ∧ t*v - t*ε ≤ log (1 + t*v) := by
  have hs : ContinuousAt (fun t => 1 + t * v) (0 : ℝ) := by fun_prop
  have ha := (continuousAt_const (y := (0:ℝ))).eventually_lt hs (by simp)
  have hb := (continuousAt_const (y := v - ε)).eventually_lt
    ((continuousAt_const (y := v)).div hs (by simp)) (by simpa using hε)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ha, mem_nhdsWithin_of_mem_nhds hb,
    self_mem_nhdsWithin] with t hpos hlt ht
  refine ⟨hpos, le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)⟩
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left hlt.le (le_of_lt ht)).trans_eq ?_
  rw [Pi.div_apply]
  field_simp
  ring

private def Drop (ν : S → n → ℝ) (κ δ : ℝ) : Prop :=
  ∀ (x y : n → ℝ) (c : ℝ), 0 < c → (∀ i, c ≤ x i) → (∀ i, 0 ≤ y i) →
    (∀ i j, log (c + x i) ≤ log (c + x j) + δ) →
    ∑ i, x i = ∑ i, y i →
    ∀ u : S, (∑ i, ν u i * y i) ≤ κ/2 * ∑ i, y i →
    (∑ i, log (c + y i)) + δ ≤ ∑ i, log (c + x i)

private theorem exists_drop [Nonempty n] [Finite S]
    {ν : S → n → ℝ} {κ : ℝ} (hκ : 0 < κ) (hν : ∀ u, κ * Fintype.card n ≤ ∑ i, ν u i) :
    ∃ δ > 0, Drop ν κ δ := by
  have he : 0 < κ / 16 := by positivity
  have disc := eventually_all.mpr fun u => eventually_all.mpr fun i =>
    discount he (ν u i - κ/2)
  obtain ⟨t, ha, ht⟩ := (disc.and self_mem_nhdsWithin).exists
  change 0 < t at ht
  let δ := t * (κ / 16)
  have hd : 0 < δ := mul_pos ht he
  refine ⟨δ, hd, ?_⟩
  intro x y c hc hx hy hxy hs u hbias
  let w (i) := t * (ν u i - κ / 2)
  have hw : (Fintype.card n : ℝ) * (8 * δ) ≤ ∑ i, w i := by
    simp only [w, δ, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
    linear_combination t * (hν u)
  have disc : ∑ i, (w i - δ) ≤ ∑ i, log (1 + w i) :=
    Finset.sum_le_sum fun i _ => (ha u i).2
  have bias : ∑ i, w i * y i ≤ 0 := by
    simp only [w, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hbias)
  obtain ⟨j, hj⟩ := Finite.exists_max x
  have hMax : (∑ i, (c + y i)) ≤ (Fintype.card n : ℝ) * (c + x j) := by
    rw [Finset.sum_add_distrib, ← hs, ← Finset.sum_add_distrib]
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => add_le_add_right (hj i) c)
  have h := tangential y hy hc (by linarith only [hx j]) hMax w
    ((by positivity : (0:ℝ) ≤ Fintype.card n * (8 * δ)).trans hw) bias (fun i => (ha u i).1)
  have hLow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hxy j i)
  have hcδ : δ ≤ Fintype.card n * δ :=
    le_mul_of_one_le_left hd.le (by exact_mod_cast Fintype.card_pos)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at disc
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hLow
  linarith only [hd, hw, disc, h, hLow, hcδ]

/-! ### Bucket selection -/

private theorem pigeon {ι : Type} (f : ι → ℝ) {s : Finset ι} {b : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (h : b * Fintype.card n < s.card)
    (h0 : ∀ i, 0 ≤ f i) (hb : ∀ i, f i < b * δ) :
    ∃ e : n ↪ ι, (∀ i, e i ∈ s) ∧ ∀ i j, f (e i) ≤ f (e j) + δ := by
  let bin (i) := ⌊f i / δ⌋₊
  have hn i := div_nonneg (h0 i) hδ.le
  have hr (i) (_ : i ∈ s) : bin i ∈ Finset.range b :=
    Finset.mem_range.mpr ((Nat.floor_lt (hn i)).mpr ((div_lt_iff₀ hδ).mpr (hb i)))
  rw [← Finset.card_range b] at h
  obtain ⟨k, _, hmany⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hr h
  rw [← Fintype.card_coe] at hmany
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hmany.le
  have he i := Finset.mem_filter.mp (e i).property
  refine ⟨e.trans (.subtype _), (fun i => (he i).1), fun i j => ?_⟩
  change f (e i) ≤ f (e j) + δ
  have lo : bin (e j) * δ ≤ f (e j) := (le_div_iff₀ hδ).mp (Nat.floor_le (hn _))
  have hi : f (e i) < (bin (e i) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  rw [(he i).2.trans (he j).2.symm] at hi
  linarith only [hi, lo]

/-! ### Potential and its bounds -/

private def part (p : Pace L) (k : ℕ) (α : Mono L) (l : Lane L) : ℝ :=
  log (threshold p k + laneMass p.w α l) - log (threshold p k)

variable {p : Pace L} {k : ℕ} {α : Mono L}

private theorem part_nonneg (hk : 0 < k) (l : Lane L) :
    0 ≤ part p k α l :=
  sub_nonneg.mpr <| Real.log_le_log (threshold_pos p hk)
    (le_add_of_nonneg_right (laneMass_nonneg ..))

private theorem max_range (hL : 1 ≤ L) :
    log (2 * (m L : ℝ)^2) - log (lam L ^ 2) ≤ 5 * (L : ℝ)^2 := by
  simp only [m, Nat.cast_pow, Nat.cast_ofNat, lam, Real.log_mul (by positivity : (2:ℝ) ≠ 0)
    (show ((2:ℝ)^L)^2 ≠ 0 by positivity), Real.log_pow, Real.log_inv]
  have h2 : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (L : ℝ))]

private theorem part_le (hL : 1 ≤ L) (hk : 0 < k) (hα : Light p k α) (l : Lane L) :
    part p k α l ≤ 5 * (L : ℝ)^2 := by
  have := lam_pos L
  have hm : 1 ≤ (m L : ℝ) := by exact_mod_cast m_pos L
  have := p.N_pos
  have h : threshold p k ≤ (m L : ℝ)^2 * k * p.N := by
    unfold threshold
    gcongr
    exact (lam_le_one L).trans hm
  have hi : laneMass p.w α l ≤ (m L : ℝ)^2 * k * p.N :=
    le_trans (Finset.single_le_sum (f := laneMass p.w α)
      (fun _ _ => laneMass_nonneg ..) (Finset.mem_univ l)) hα
  have hi' : threshold p k + laneMass p.w α l ≤ 2 * (m L : ℝ)^2 * (k * (p.N : ℝ)) := by
    linarith only [h, hi]
  unfold part
  refine (sub_le_sub_right (Real.log_le_log
    (add_pos_of_pos_of_nonneg (threshold_pos p hk) (laneMass_nonneg ..)) hi') _).trans ?_
  rw [threshold, mul_assoc ((lam L)^2), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity : (lam L)^2 ≠ 0) (by positivity), add_sub_add_right_eq_sub]
  exact max_range hL

private def score (p : Pace L) (k : ℕ) (α : Mono L) : ℝ := ∑ l, part p k α l

private theorem score_nonneg (hk : 0 < k) : 0 ≤ score p k α :=
  Finset.sum_nonneg fun _ _ => part_nonneg hk _

private theorem score_max (hL : 1 ≤ L) (hk : 0 < k) (hα : Light p k α) :
    score p k α ≤ 5 * (L : ℝ)^7 := by
  refine (Finset.sum_le_sum fun _ _ => part_le hL hk hα _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r, Nat.cast_pow]
  exact le_of_eq (by ring)

private theorem score_mono (hk : 0 < k) {β : Mono L} (hle : β ≤ α) :
    score p k β ≤ score p k α :=
  Finset.sum_le_sum fun _ _ => sub_le_sub_right (Real.log_le_log
    (add_pos_of_pos_of_nonneg (threshold_pos p hk) (laneMass_nonneg ..))
    (add_le_add le_rfl (laneMass_mono _ hle _))) _

variable {W : ℕ → Mono L → Prop} {ν : S → n → ℝ} {κ δ : ℝ}

private theorem score_drop (hk : 0 < k) (hdrop : Drop ν κ δ)
    {e : n ↪ Lane L} {β γ : Mono L} (hgrade : SameGrade e β γ)
    (hmem : ∀ i, threshold p k ≤ laneMass p.w β (e i))
    (hbin : ∀ i j, part p k β (e i) ≤ part p k β (e j) + δ)
    (u : S) (hbias : charge e p.w (ν u) γ ≤ κ/2 * blockMass e p.w β) :
    score p k γ + δ ≤ score p k β := by
  unfold score part
  rw [sum_eq_block_add_off e]
  conv_rhs => rw [sum_eq_block_add_off e]
  rw [add_right_comm]
  refine add_le_add ?_ (Finset.sum_le_sum fun l hl => ?_)
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_add_eq_add_sub]
    have hm := hgrade.blockMass_eq p.w
    rw [hm] at hbias
    refine sub_le_sub_right (hdrop (fun i => laneMass p.w β (e i))
      (fun i => laneMass p.w γ (e i)) _ (threshold_pos p hk) hmem
      (fun _ => laneMass_nonneg ..) (fun i j => ?_) hm u hbias) _
    unfold part at hbin
    linarith only [hbin i j]
  · rw [hgrade.laneMass_off p.w (by simpa [Set.mem_range] using hl)]

variable [Nonempty n]

private theorem range_obstruction (hW : Walk p k ν κ W)
    (hL : 1 ≤ L) (hk : 0 < k)
    (hδ : 0 < δ) (hdrop : Drop ν κ δ)
    (b : ℕ) (hb : b * Fintype.card n ≤ L^3) (hb' : 5 * (L:ℝ)^2 < b * δ) :
    depth L * δ ≤ 5 * (L : ℝ)^7 := by
  have claim (s : ℕ) (hs : s ≤ depth L) :
      ∃ α, W s α ∧ Light p k α ∧ score p k α + s * δ ≤ 5 * (L : ℝ)^7 := by
    induction s with
    | zero =>
      obtain ⟨α, hw, ha⟩ := hW.start
      exact ⟨_, hw, ha, by simpa using score_max hL hk ha⟩
    | succ s ih =>
      obtain ⟨α, hw, ha, hsc⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨β, hle, hm, hstep⟩ := hW.step s hs α hw ha
      have hb0 := ha.mono hle
      obtain ⟨e, he, hbin⟩ := pigeon (part p k β) hδ (lt_of_le_of_lt hb hm)
        (part_nonneg hk) (fun _ => (part_le hL hk hb0 _).trans_lt hb')
      have hmem i := (Finset.mem_filter.mp (he i)).2
      obtain ⟨i⟩ := ‹Nonempty n›
      obtain ⟨γ, u, hγ, hg, hbias⟩ :=
        hstep e ((hmem i).trans (laneMass_le_blockMass ..))
      refine ⟨_, hγ, hb0.grade hg, ?_⟩
      have h := (score_drop hk hdrop hg hmem hbin u hbias).trans (score_mono hk hle)
      push_cast
      linarith only [h, hsc]
  obtain ⟨_, _, _, h⟩ := claim _ le_rfl
  exact le_trans (le_add_of_nonneg_left (score_nonneg hk)) h

/-- Impossibility of a walk game for large L. -/
theorem obstruction [Finite S] (hκ : 0 < κ) (hν : ∀ u, κ * Fintype.card n ≤ ∑ i, ν u i) :
    ∀ᶠ L in atTop, ∀ (p : Pace L) (k : ℕ), 0 < k → ∀ W, ¬Walk p k ν κ W := by
  obtain ⟨δ, hδ, hdrop⟩ := exists_drop hκ hν
  obtain ⟨d, hd⟩ := exists_nat_gt (5 / δ)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (d * Fintype.card n)] with
    L hL hL' p k hk W hW
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hd' := (div_lt_iff₀ hδ).mp hd
  have hl' : 5 < L * δ :=
    hd'.trans_le (mul_le_mul_of_nonneg_right (by
      exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ Fintype.card_pos) hL') hδ.le)
  have range : depth L * δ ≤ 5 * (L : ℝ)^7 := by
    refine range_obstruction hW hL hk hδ hdrop (d * L^2) ?_ ?_
    · rw [mul_right_comm, pow_succ' L 2]
      exact Nat.mul_le_mul_right _ hL'
    · push_cast
      rw [mul_right_comm (d:ℝ)]
      exact mul_lt_mul_of_pos_right hd' (by positivity)
  rw [depth, Nat.cast_pow, pow_succ' _ 7, mul_right_comm] at range
  exact (mul_lt_mul_of_pos_right hl' (by positivity : 0 < (L : ℝ)^7)).not_ge range

end Walk

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
