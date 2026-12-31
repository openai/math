module

public import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Shadowing almost-geodesic paths in CAT(0) spaces

Key simplification for the use of long durations in Papers 4 and 5. If
a point at each duration lies uniformly near all the later chords, we
find an honest ray with the same property (against the points); here
"near" means distance bounded by a small constant times duration. This
even works when there is no local compactness.

Proof idea. Take centers minimizing tail radius at each time separately;
they match closely enough under radial contraction to take the inverse
limit at infinity. No actual minimizers needed.
-/

open Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Langlands

section
variable {X : Type*} [MetricSpace X] [CAT0 X]
variable {s t u : ℝ}

private lemma scale_again (o x : X) (hs : 0 < s) (ht : s ≤ t) (hu : t ≤ u) :
    interp o (interp o x (t/u)) (s/t) = interp o x (s/u) := by
  have h : 0 < t := hs.trans_le ht
  have h' : 0 < u := h.trans_le hu
  rw [interp_interp_left o x (by positivity) ((div_le_one h').mpr hu)
    (by positivity) ((div_le_one h).mpr ht), div_mul_div_cancel₀ h.ne']

private lemma shorter (o x y : X) (hs : 0 < s) (ht : s ≤ t) :
    dist (interp o x (s/t)) (interp o y (s/t)) / s ≤ dist x y / t := by
  have h : 0 < t := hs.trans_le ht
  apply (div_le_iff₀ hs).mpr
  apply (dist_interp_interp_le _ _ _ _ (by positivity) ((div_le_one h).mpr ht)).trans_eq
  rw [dist_self]
  ring

private def Good (o : X) (f : ℝ → X) (s : ℝ) (x : X) (b : ℝ) : Prop :=
  ∀ᶠ u in atTop, (dist x (interp o (f u) (s/u)) / s)^2 ≤ b

variable {o : X} {f : ℝ → X} {x y : X} {b c : ℝ}

private lemma Good.back (hx : Good o f t x b) (hs : 0 < s) (ht : s ≤ t) :
    Good o f s (interp o x (s/t)) b := by
  unfold Good
  filter_upwards [hx, eventually_ge_atTop t] with u hx hu
  rw [← scale_again _ _ hs ht hu]
  exact (pow_le_pow_left₀ (by positivity) (shorter _ _ _ hs ht) 2).trans hx

private lemma Good.mid (hx : Good o f s x b) (hy : Good o f s y c) :
    Good o f s (interp x y (1/2)) ((b+c)/2 - (dist x y / s)^2 / 4) := by
  unfold Good
  filter_upwards [hx, hy] with u hx hy
  let z := interp o (f u) (s/u)
  have e := dist_interp_sq_le (t := 1/2) x y z (by norm_num) (by norm_num)
  have e' := mul_le_mul_of_nonneg_right e (sq_nonneg s⁻¹)
  change (dist x z / s)^2 ≤ b at hx
  change (dist y z / s)^2 ≤ c at hy
  change (dist (interp x y (1/2)) z / s)^2 ≤ _
  linear_combination hx/2 + hy/2 + e'

omit [CAT0 X] in
private lemma Good.mono (hx : Good o f s x b) (h : b ≤ c) : Good o f s x c :=
  Eventually.mono hx (fun _ h' => h'.trans h)

variable [CompleteSpace X] {ε : ℝ}

private lemma inverseLimit (hε : 0 ≤ ε)
    (hf : ∀ s, 0 < s → Good o f s (f s) (ε^2)) :
    ∃ g : ℝ → X, (∀ s : ℝ, 0 < s → ∀ t ≥ s, interp o (g t) (s/t) = g s) ∧
      ∀ s : ℝ, 0 < s → dist (g s) (f s) ≤ 2*ε*s := by
  let B : Set ℝ := {b | ∀ s, 0 < s → ∃ x, Good o f s x b}
  have hε' : ε^2 ∈ B := fun s hs => ⟨_,hf s hs⟩
  have hB : BddBelow B := by
    use 0
    intro b hb
    obtain ⟨x,hx⟩ := hb 1 zero_lt_one
    obtain ⟨u,hu⟩ := Eventually.exists hx
    exact (sq_nonneg _).trans hu
  let R := sInf B
  obtain ⟨b,-,hb,hbB⟩ := exists_seq_tendsto_sInf ⟨_, hε'⟩ hB
  let t (n : ℕ) : ℝ := n + 1
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose x hx using fun n => hbB n (t n) (by unfold t; positivity)
  let y (s n) := interp o (x n) (s/t n)
  have hy s (hs : 0 < s) : CauchySeq (y s) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    let r := (δ/s)^2
    have hr : 0 < r := by unfold r; positivity
    have : R-r/8 ∉ B := fun h => (csInf_le hB h).not_gt (sub_lt_self _ (by positivity))
    change ¬(∀ s, 0 < s → ∃ x, Good o f s x (R-r/8)) at this
    push Not at this
    obtain ⟨p,hp,bad⟩ := this
    let q := max s p
    have hq : 0 < q := hs.trans_le (le_max_left ..)
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((ht.eventually (eventually_ge_atTop q)).and
        (hb.eventually (ge_mem_nhds (show R < R+r/8 by linarith))))
    refine ⟨N,fun m hm n hn => ?_⟩
    obtain ⟨htm,hbm⟩ : q ≤ t m ∧ b m ≤ R+r/8 := hN m hm
    obtain ⟨htn,hbn⟩ : q ≤ t n ∧ b n ≤ R+r/8 := hN n hn
    unfold y
    rw [← scale_again _ _ hs (le_max_left ..) htm,
      ← scale_again _ _ hs (le_max_left ..) htn,
      ← div_lt_div_iff_of_pos_right hs]
    refine (shorter _ _ _ hs (le_max_left ..)).trans_lt ?_
    change dist (y q m) (y q n) / q < _
    have h : Good o f q _ _ :=
      ((hx m).back hq htm).mid ((hx n).back hq htn)
    have : (dist (y q m) (y q n) / q)^2 < r := by
      by_contra! he
      exact bad _ ((h.back hp (le_max_right ..)).mono (by
        change (b m + b n)/2 - (dist (y q m) (y q n) / q)^2 / 4 ≤ R-r/8
        linarith))
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp this
  let : Nonempty X := ⟨o⟩
  let g (s) := limUnder atTop (y s)
  have hg s (hs : 0 < s) : Tendsto (y s) atTop (𝓝 (g s)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hy s hs))
  refine ⟨g,fun s hs q hq => ?_, fun s hs => ?_⟩
  · have he := tendsto_const_nhds (x := o) |>.interp (hg q (hs.trans_le hq))
      (tendsto_const_nhds (x := s/q))
    refine tendsto_nhds_unique (he.congr' ?_) (hg s hs)
    exact (ht.eventually (eventually_ge_atTop q)).mono
      (fun n hn => scale_again o (x n) hs hq hn)
  · apply (div_le_iff₀ hs).mp
    suffices h : (dist (g s) (f s) / s)^2 ≤ 4 * ((R+ε^2)/2) by
      apply le_of_sq_le_sq _ (by positivity)
      have : R ≤ ε^2 := csInf_le hB hε'
      linarith
    apply le_of_tendsto_of_tendsto
      ((((hg s hs).dist tendsto_const_nhds).div_const s).pow 2)
      (tendsto_const_nhds.mul ((hb.add tendsto_const_nhds).div_const 2))
    filter_upwards [ht.eventually (eventually_ge_atTop s)] with n hn
    obtain ⟨u,hu⟩ := Eventually.exists (((hx n).back hs hn).mid (hf s hs))
    have he : 0 ≤ (b n+ε^2)/2 - (dist (y s n) (f s) / s)^2 / 4 :=
      (sq_nonneg _).trans hu
    change (dist (y s n) (f s) / s)^2 ≤ 4 * ((b n+ε^2)/2)
    linarith

end

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
  {o : X} {f : ℝ → X} {ε : ℝ}

public theorem rayOfAlmost (hε : 0 ≤ ε)
    (hf : ∀ s : ℝ, 0 < s → ∀ᶠ t : ℝ in atTop, dist (f s) (interp o (f t) (s/t)) ≤ s*ε) :
    ∃ (v : ℝ) (_ : 0 ≤ v) (g : ℝ → X), g 0 = o ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (g s) (g t) = |s - t| * v) ∧
      (∀ s : ℝ, 0 < s → dist (g s) (f s) ≤ 2*ε*s) := by
  obtain ⟨r,hr,hr'⟩ := inverseLimit (o := o) (f := f) hε fun s hs =>
    (hf s hs).mono fun _ h => pow_le_pow_left₀ (by positivity) ((div_le_iff₀' hs).mpr h) _
  let g s := if 0 < s then r s else o
  refine ⟨dist (r 1) o, dist_nonneg, g, by simp [g], fun s t hs ht => ?_,
    fun s hs => by simpa [g,hs] using hr' s hs⟩
  obtain ⟨u, hsu, htu, hu⟩ : ∃ u, s ≤ u ∧ t ≤ u ∧ 1 ≤ u :=
    ⟨max (max s t) 1, (le_max_left ..).trans (le_max_left ..),
      (le_max_right ..).trans (le_max_left ..), le_max_right ..⟩
  have hpos : 0 < u := zero_lt_one.trans_le hu
  have hg (t) (ht : 0 ≤ t) (htu : t ≤ u) : g t = interp o (r u) (t/u) := by
    rcases ht.eq_or_lt with rfl|ht
    · simp [g]
    · rw [hr t ht u htu]; exact ite_eq_left ht
  rw [hg s hs hsu, hg t ht htu, dist_interp_interp _ _ (by positivity)
      ((div_le_one hpos).mpr hsu) (by positivity) ((div_le_one hpos).mpr htu),
    ← hr 1 zero_lt_one u hu,
    dist_interp_left _ _ (by positivity) ((div_le_one hpos).mpr hu),
    ← sub_div, abs_div, abs_of_pos hpos]
  ring

/-- If velocity is known at time one up to the same precision, we can
insist on an exact speed (assuming it is larger than the error bound). -/
public theorem shadow_speed (hε : 0 ≤ ε)
    (hf : ∀ s : ℝ, 0 < s → ∀ᶠ t : ℝ in atTop, dist (f s) (interp o (f t) (s/t)) ≤ s*ε)
    {v : ℝ} (hv : |dist o (f 1) - v| ≤ ε) (hv' : 3*ε < v) :
    ∃ (g : ℝ → X), g 0 = o ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (g s) (g t) = |s - t| * v) ∧
      (∀ s : ℝ, 0 < s → dist (g s) (f s) ≤ 5*ε*s) := by
  have hv0 : 0 < v := (by positivity : 0 ≤ 3*ε).trans_lt hv'
  obtain ⟨w,_,r,r0,hr,hr'⟩ := rayOfAlmost hε hf
  have hw : |v - w| ≤ 3*ε := by
    have hc := hr 1 0 zero_le_one le_rfl
    rw [sub_zero, abs_one, one_mul, r0] at hc
    apply (abs_sub_le v (dist o (f 1)) w).trans
    rw [abs_sub_comm v, dist_comm o, ← hc]
    have hd := abs_dist_sub_le (f 1) (r 1) o
    rw [dist_comm o] at hv
    rw [dist_comm (f 1) (r 1)] at hd
    linarith [hr' 1 zero_lt_one]
  have hw0 : 0 < w := by linarith [le_of_abs_le hw]
  refine ⟨fun s => r (s*v/w), by simp [r0], fun s t hs ht => ?_, fun s hs => ?_⟩
  · rw [hr _ _ (by positivity) (by positivity), ← sub_div, ← sub_mul, abs_div, abs_mul,
      abs_of_pos hw0, abs_of_pos hv0, div_mul_cancel₀ _ hw0.ne']
  · apply (dist_triangle _ (r s) _).trans
    rw [hr _ _ (by positivity) hs.le, show s*v/w - s = s*(v-w)/w by field_simp,
      abs_div, abs_mul, abs_of_pos hw0, abs_of_pos hs, div_mul_cancel₀ _ hw0.ne']
    linarith [mul_le_mul_of_nonneg_left hw hs.le, hr' s hs]

end OAI.NumberTheory.Langlands.LatticeModifications
