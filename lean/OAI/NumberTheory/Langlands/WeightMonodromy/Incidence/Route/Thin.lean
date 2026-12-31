module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.Open
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Light

/-!
# Caps at individual primes

An overlap in fine meshes determines the prime uniquely, by
logarithmic spacing. When both sides fit, the weight from any one
prime at a vertex is a small fraction. With cuts, and a rain estimate,
rows of overlaps are `Light`.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

open Real Finset

variable {V L ι κ : Type*} [Fintype V]
variable {P : Route V L} {Q : Meshed L ι} {U : Meshed L κ}

private lemma spacing {x y : ℝ} (hx : ∃ n : ℕ, exp x = n) (hy : ∃ n : ℕ, exp y = n)
    (hlt : x < y) : 1 ≤ (y - x) * exp y := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  have hnm : n < m := by rwa [← Nat.cast_lt (α := ℝ), ← hn, ← hm, exp_lt_exp]
  have he : exp x + 1 ≤ exp y := by rw [hn, hm]; exact_mod_cast hnm
  have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (x - y)) (exp_pos y).le
  rw [← exp_add, sub_add_cancel] at ht
  linarith only [ht, he]

lemma Ranged.spacing {v v' : V} (a : P.Ranged)
    (hv : v ∈ P.active) (hv' : v' ∈ P.active)
    (hlt : P.logP v < P.logP v') : 2 * P.η < P.logP v' - P.logP v := by
  have g := Route.spacing (a.logP_integer v hv) (a.logP_integer v' hv') hlt
  have he : P.η * exp (P.logP v') ≤ P.τ := by
    rw [Scale.η, ← exp_add]
    refine (exp_le_exp.mpr ?_).trans a.τ_min
    linarith only [a.logP_le v' hv', a.one]
  exact lt_of_mul_lt_mul_right
    (show (2 * P.η) * exp (P.logP v') < _ by
      linarith only [g, he, a.τ_tiny]) (exp_pos _).le

lemma Ranged.unique {z : Q.Vert} {h : U.Vert} {v v' : V} (a : P.Ranged)
    (hq : Q.Fine P.η) (hu : U.Fine P.η)
    (b : P.Overlap Q U z h v) (b' : P.Overlap Q U z h v') :
    P.logP v = P.logP v' := by
  obtain ⟨x, hx, kx⟩ := b.hit
  obtain ⟨y, hy, ky⟩ := b'.hit
  obtain ⟨hl, hr⟩ := Seg.mem_shift.mp kx
  obtain ⟨hl', hr'⟩ := Seg.mem_shift.mp ky
  have hz := hq.seg_span z
  have hh := hu.seg_span h
  rw [Seg.span] at hz hh
  rcases lt_trichotomy (P.logP v) (P.logP v') with g|g|g
  · linarith only [a.spacing b.active b'.active g, hx.1, hy.2, hr, hl', hz, hh]
  · exact g
  · linarith only [a.spacing b'.active b.active g, hy.1, hx.2, hr', hl, hz, hh]

variable [Finite L]

namespace Ranged

section share

variable {Q U : Side L} (a : P.Ranged) (hl : P.Low Q) (hu : P.High U)
include a

omit [Finite L] in
private lemma four : (2 * P.R * P.τ) * (2 * P.R) ≤ P.ε := by
  refine le_trans ?_ (a.ε_large 3 (by decide))
  have h : 0 ≤ (P.R - 4) * (P.R ^ 2 * P.τ) :=
    mul_nonneg (by linarith only [a.large_1000])
      (mul_nonneg (sq_nonneg _) a.τ_pos.le)
  linarith only [h]

include hl hu

lemma lowShare_le {v : V} (hv : v ∈ P.active)
    (hp : Q.I.lo - U.I.hi ≤ P.logP v) : P.lowShare Q U v ≤ P.ε * P.n v := by
  have hf := factor_upper a.toGood hl.toGood hu.toGood
  have fit : P.Fit Q U := ⟨a.toValid, hl, hu⟩
  have h₀ : 0 ≤ (2 * P.R * P.τ) :=
    mul_nonneg (mul_nonneg (by norm_num) a.R_pos.le) a.τ_pos.le
  have k : P.factor Q U / U.horiz * exp (-P.logP v) ≤ 2 * P.R * P.τ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hu.horiz_pos]
    refine ((mul_le_of_le_one_left (exp_pos _).le hf).trans (fit.sep_low hp)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [h₀]) hu.horiz_pos.le
  apply mul_le_mul_of_nonneg_right _ (a.npos v).le
  rw [mul_comm (P.logP v) _, ← mul_assoc]
  exact (mul_le_mul k (a.logP_le v hv) (a.logP_pos v hv).le h₀).trans a.four

lemma highShare_le {v : V} (hv : v ∈ P.active) {s : ℝ} (hs : s ≤ U.I.hi) :
    P.highShare Q U s v ≤ P.ε * P.n v := by
  have hf := factor_upper a.toGood hl.toGood hu.toGood
  have fit : P.Fit Q U := ⟨a.toValid, hl, hu⟩
  have h₀ : 0 ≤ (2 * P.R * P.τ) :=
    mul_nonneg (mul_nonneg (by norm_num) a.R_pos.le) a.τ_pos.le
  have k : P.factor Q U / Q.vert * exp s ≤ 2 * P.R * P.τ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl.vert_pos]
    exact (mul_le_of_le_one_left (exp_pos _).le hf).trans (fit.sep_high hs)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul k (a.logP_le v hv) (a.logP_pos v hv).le h₀).trans a.four) (a.npos v).le

lemma lowShare_prime {p : ℝ} (hp : Q.I.lo - U.I.hi ≤ p) :
    ∑ v ∈ P.places p, P.lowShare Q U v ≤ P.ε := by
  have g : P.ε * (∑ v ∈ P.places p, P.n v) ≤ P.ε :=
    mul_le_of_le_one_right a.ε_pos.le (a.sum_le _)
  refine le_trans ?_ g
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨hv', rfl⟩ := mem_places.mp hv
  exact a.lowShare_le hl hu hv' hp

lemma highShare_prime (p : ℝ) {s : ℝ} (hs : s ≤ U.I.hi) :
    ∑ v ∈ P.places p, P.highShare Q U s v ≤ P.ε := by
  have g : P.ε * (∑ v ∈ P.places p, P.n v) ≤ P.ε :=
    mul_le_of_le_one_right a.ε_pos.le (a.sum_le _)
  refine le_trans ?_ g
  rw [mul_sum]
  exact sum_le_sum fun _ hv => a.highShare_le hl hu (mem_places.mp hv).1 hs

end share

end Ranged

/-- Thin pair of meshes. -/
structure Thin (P : Route V L) (Q : Meshed L ι) (U : Meshed L κ) :
    Prop extends P.Ranged where
  lo : P.Low Q.toSide
  hi : P.High U.toSide
  low_part : Q.I.Partition Q.cell
  high_part : U.I.Partition U.cell
  low_fine : Q.Fine P.η
  high_fine : U.Fine P.η

namespace Thin

variable (a : P.Thin Q U)
include a

omit [Finite L] in
lemma low : Q.Good := ⟨a.lo.toGood, a.low_part⟩
omit [Finite L] in
lemma high : U.Good := ⟨a.hi.toGood, a.high_part⟩

lemma toOpen : P.Open Q U :=
  Open.of_fit a.toGood a.low a.high a.lo a.hi

omit [Finite L] in
lemma unique {z : Q.Vert} {h : U.Vert} {v v' : V}
    (b : P.Overlap Q U z h v) (b' : P.Overlap Q U z h v') :
    P.logP v = P.logP v' :=
  a.toRanged.unique a.low_fine a.high_fine b b'

lemma edge_low (z : Q.Vert) (h : U.Vert) :
    P.overlapWeight Q U z h ≤ P.ε * Q.lowMass P.vol z := by
  rw [mul_comm]
  have hm := (a.low.lowMass_pos a.vol_pos z).le
  by_cases hw : P.overlapWeight Q U z h = 0
  · exact hw.trans_le (mul_nonneg hm a.ε_pos.le)
  obtain ⟨v, b⟩ := exists_overlap hw
  rw [← sum_singleton (P.overlapWeight Q U z) h]
  refine (a.toOpen.edge_set_low z {h} (P.places (P.logP v))
    (fun _ hv => (mem_places.mp hv).1) ?_).trans ?_
  · intro j hj v' b'
    obtain rfl := mem_singleton.mp hj
    exact mem_places.mpr ⟨b'.active, a.unique b' b⟩
  · refine mul_le_mul_of_nonneg_left (a.lowShare_prime a.lo a.hi ?_) hm
    obtain ⟨x, hx, hx'⟩ := b.hit
    have hl := Seg.mem_mono (a.low.seg_le z) hx
    have hr := Seg.mem_mono (a.high.seg_le h) (Seg.mem_shift.mp hx')
    linarith only [hl.1, hr.2]

lemma edge_set_high (h : U.Vert) (s : Finset Q.Vert)
    (hs : ∀ z ∈ s, ∀ z' ∈ s, ∀ v v', P.Overlap Q U z h v → P.Overlap Q U z' h v' →
      P.logP v = P.logP v') :
    ∑ z ∈ s, P.overlapWeight Q U z h ≤ P.ε * U.highMass P.vol h := by
  have hm := (a.high.highMass_pos a.vol_pos h).le
  by_cases hw : ∀ z ∈ s, P.overlapWeight Q U z h = 0
  · rw [sum_eq_zero hw]
    exact mul_nonneg a.ε_pos.le hm
  push Not at hw
  obtain ⟨z, hz, hw⟩ := hw
  obtain ⟨v, b⟩ := exists_overlap hw
  rw [mul_comm]
  refine (a.toOpen.edge_set_high h s (P.places (P.logP v))
    (fun _ hv => (mem_places.mp hv).1)
    (fun j hj v' b' => mem_places.mpr ⟨b'.active, hs j hj z hz v' v b' b⟩)).trans ?_
  exact mul_le_mul_of_nonneg_left (a.highShare_prime a.lo a.hi _
    (Seg.mem_mono (a.high.seg_le h) (a.high.seg_pos h).rep_mem).2.le) hm

lemma light_low [Fintype κ] (rain : P.LowRain Q.toSide U.toSide P.ε)
    (cut : P.LowCut Q U) (z : Q.Vert) :
    Light P.ε (Q.lowMass P.vol z) (P.weight Q U z) where
  pos := a.low.lowMass_pos a.vol_pos z
  nonneg := a.toOpen.weight_nonneg z
  total := (rain.sum_weight a.vol_pos a.low a.high cut z).trans_eq (mul_comm ..)
  small h := by rw [← cut.overlapWeight a.low]; exact a.edge_low z h

lemma light_high [Fintype ι] {ρ : Type*} [Fintype ρ]
    (rain : P.HighRain Q.toSide U.toSide P.ε) (cut : P.LowCut Q U)
    (back : P.HighCut Q.toSide U) (k : Q.Vert → ρ)
    (hk : ∀ z z' h v v', k z = k z' → P.Overlap Q U z h v → P.Overlap Q U z' h v' →
      P.logP v = P.logP v') (h : U.Vert) :
    Light P.ε (U.highMass P.vol h) (groupSum k fun z => P.weight Q U z h) where
  pos := a.high.highMass_pos a.vol_pos h
  nonneg _ := sum_nonneg fun z _ => a.toOpen.weight_nonneg z h
  total := by
    rw [univ_sum_groupSum]
    exact (rain.sum_weight a.vol_pos a.low a.high cut back h).trans_eq (mul_comm ..)
  small i := by
    classical
    rw [← cut.overlapWeight a.low, groupSum_apply]
    exact a.edge_set_high h _ fun _ hz _ hz' _ _ => hk _ _ _ _ _
      ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm)

end Thin

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route
