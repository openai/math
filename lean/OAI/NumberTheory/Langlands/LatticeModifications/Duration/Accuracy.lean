module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Profile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp

import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank

/-!
# Prefix profiles

From relative error for lengths through double width,
bound profiles by secants through the given width.
Also before evaluation, since we can average length bounds there.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open Geometry.Langlands Probability.Langlands

open _root_.MeasureTheory Filter _root_.Topology

section
variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o z : X}

private lemma tail_packet (h u : ℝ) (hu : 0 ≤ u) :
    (displacement o (packet o z h)).real (Set.Ioi u) =
      (displacement o z).real (Set.Ioi (-(h-u))) := by
  rw [← sub_zero u, ← profit_shift, shift_zero, sub_zero, neg_sub, ← profit_shift]
  apply le_antisymm _ (profit_mono le_sup_left _)
  exact (profit_sup ..).trans (by rw [profit_zero (le_shift o hu), add_zero])

public lemma Accurate.outside {W m ε : ℝ} (hz : Accurate o z W m ε)
    {h u : ℝ} (hh : 0 ≤ h) (hu : h ≤ u) :
    (displacement o (packet o z h)).real (Set.Ioi u) = 0 := by
  rw [tail_packet _ _ (hh.trans hu), neg_sub, ← sub_zero (u-h), ← profit_shift, shift_zero]
  exact profit_zero (hz.1.trans (le_shift o (sub_nonneg.mpr hu)))

public lemma accurate {ε m W : ℝ} (hm : 0 < m) (he : 0 ≤ ε) (hw : 0 < W)
    (b : ∀ w, 0 < w → w ≤ 2*W →
      gap (packet o z w) o ∈ Set.Icc ((1-ε/3)*(m*w)) ((1+ε/3)*(m*w))) :
    Accurate o z W m ε := by
  have le : z ≤ o := by
    rw [← gap_eq_zero]
    refine le_antisymm ?_ (gap_nonneg ..)
    have t : Tendsto (fun w => w) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have t' := (t.const_mul m).const_mul (1+ε/3)
    rw [mul_zero,mul_zero] at t'
    apply ge_of_tendsto t'
    filter_upwards [self_mem_nhdsWithin, t.eventually (ge_mem_nhds (by positivity : 0 < 2*W))]
      with w (pos : 0 < w) bound
    exact (gap_mono_left ((le_shift z pos.le).trans le_sup_left) _).trans (b _ pos bound).2
  refine ⟨le, fun h _ hl u ⟨hn,hu⟩ => ?_⟩
  rw [tail_packet _ _ hn]
  have hp : 0 < h-u := sub_pos.mpr hu
  have hW : h-u ≤ W := (sub_le_self h hn).trans hl
  generalize h-u = t at hp hW ⊢
  have a := (b t hp (by linarith)).1
  have r := (b (2*t) (by positivity) (by linarith)).2
  have e : callPayoff (displacement o z) 0 = 0 := by
    rw [callPayoff_displacement, shift_zero, gap_eq_zero.mpr le]
  have s := callSecants_callPayoff (integrable_displacement o z)
  rw [gap_packet] at a r
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hp
  · linarith only [a, e, (s (neg_neg_of_pos hp)).1, show 0 ≤ ε*m*t by positivity]
  · linarith only [a,r,(s (by linarith : -(2*t) < -t)).2]

end

open ArithmeticIntersections Arith

/-- For reading strict tails in `Accurate` in arithmetic lattices at evaluation.
Compare `ArithmeticIntersections.Arith.Place.Eval.slope_eq_edge_tail`. Use rows of dimension one,
as in the Festival rectangles here, so there's no normalization difference. -/
public lemma displacement_of_eval
    [LMS.RevalueAPI.{0}] {R : Arith} {v : R.Place}
    (e : v.Eval) {A : Row R.B} (dim : A.dim = 1) (x y : v.Lat A.bdl) :
    displacement (e.pt x) (e.pt y) = e.disp x y := by
  refine (e.disp_eq x y (integrable_displacement ..) ?_).symm
  intro t
  rw [callPayoff_displacement, ← e.pt_shift, gap, inf_comm, ← e.pt_inf,
    e.rank_pt, e.rank_pt, dim, div_one, div_one]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  {r : Station I l y} {A : Badges} {W : I → ℝ} {d : I → Badge → ℝ}
  {U : UFrame I} {q : Filter I}

public lemma Flexible.double_width (hf : Flexible r A U W d) :
    Flexible r A U (fun i => 2 * W i) d where
  positive := hf.positive
  ratio b := by
    have h := (hf.ratio b).const_mul 2
    rw [mul_zero] at h
    apply h.congr
    intro i
    ring

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] {f : Festival B T R}

public lemma Profiles.of_ultra
    (h : ∀ U : UFrame I, U.f ≤ q → Profiles f r A U.f W d) :
    Profiles f r A q W d := by
  intro n ε he
  exact mem_iff_ultrafilter.mpr fun u hu => h ⟨u⟩ hu n ε he

public lemma Flat.profiles [Complete B.R] (hw : ∀ᶠ i in U.f, 0 < W i)
    (h : Flat f r A U (fun i => 2 * W i) d) :
    Profiles f r A U.f W d := by
  intro n ε he
  filter_upwards [hw, h n (ε/3) (by positivity)] with i hw a X hX
  intro z m
  have hm : 0 < m := by
    unfold m
    rw [Station.quota_eq]
    positivity
  let s := (B.prime p).sections
  have b (e) (w) (hp : 0 < w) (hl : w ≤ 2 * W i) :
      gap (packet 0 (s.rep z e) w) 0 ∈ Set.Icc ((1-ε/3)*(m*w)) ((1+ε/3)*(m*w)) := by
    have ht : |gap (packet 0 (s.rep z e) w) 0 / (m*w) - 1| < ε/3 := a X hX w hp hl e
    rw [abs_lt] at ht
    constructor
    · rw [← le_div_iff₀ (mul_pos hm hp)]
      linarith
    · rw [← div_le_iff₀ (mul_pos hm hp)]
      linarith
  refine ⟨accurate hm he.le hw ?_, fun e => accurate hm he.le hw (b e)⟩
  intro w hp hl
  obtain ⟨hi,eq⟩ := s.avg_gap (packet 0 z w) 0
  have gz : s.Good z := (B.prime p).allBounded (rectangle_bound ..)
  rw [← eq]
  simp only [packet, (gz.shift w).rep_sup (s.good_zero _), gz.rep_shift, s.rep_zero_exact] at hi ⊢
  constructor
  · simpa using integral_mono (integrable_const _) hi (fun e => (b e w hp hl).1)
  · simpa using integral_mono hi (integrable_const _) (fun e => (b e w hp hl).2)

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
