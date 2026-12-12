module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VMonodromy
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Propagating the untwisted estimate

Work in coordinates normalized at a high point. Further in the cusp
we still have a small untwisted displacement, arbitrarily small if
our starting point was sufficiently high.

Relative to the V blueprint we use an exponential potential in the
step induction. This avoids tracking polynomial losses: we may advance
even by a sufficiently large constant in one coordinate to halve its
contribution to the potential.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
namespace Pairing

open Matrix Filter Topology Metric
open scoped Matrix.Norms.Operator

private lemma many_zeros {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (k : ℕ) (hk : k ≤ R/8) {f : ℂ → E} (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ M)
    (hz : ∀ j : ℕ, j < k → f j = 0)
    {a : ℂ} (ha : ‖a‖ ≤ R/8) : ‖f a‖ ≤ M * (1/2)^k := by
  induction k generalizing M f with
  | zero =>
    rw [pow_zero,mul_one]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
      ⟨hf, by simpa using hf.continuousOn⟩ (by rwa [frontier_closedBall _ hR.ne'])
      (subset_closure (mem_closedBall_zero_iff.mpr (by linarith)))
  | succ k ih =>
    have hk' : k ≤ R/8 := (Nat.cast_le.mpr (Nat.le_succ _)).trans hk
    have nk : ‖(k : ℂ)‖ ≤ R/8 := by simpa
    have eq (z) : (z - (k : ℂ)) • dslope f k z = f z := by
      rw [sub_smul_dslope,hz _ (Nat.lt_succ_self k),sub_zero]
    have bound : ‖dslope f k a‖ ≤ M / (R/2) * (1/2)^k := by
      refine ih (by positivity) hk' ((Complex.differentiableOn_dslope
        (closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; linarith))).mpr hf) ?_ ?_
      · intro z h
        rw [le_div_iff₀' (by positivity)]
        have h' := hb z h
        rw [← eq,norm_smul] at h'
        apply le_trans _ h'
        gcongr
        rw [mem_sphere_zero_iff_norm] at h
        linarith [norm_sub_norm_le z (k : ℂ)]
      · intro j hj
        apply (smul_eq_zero.mp ((eq j).trans (hz j (by omega)))).resolve_left
        exact sub_ne_zero.mpr (by exact_mod_cast hj.ne)
    rw [← eq a,norm_smul]
    calc
      _ ≤ R/4 * (M / (R/2) * (1/2)^k) := mul_le_mul
        (by linarith [norm_sub_le a (k : ℂ)]) bound (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp; ring

variable {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]
  {B : Pairing n} {F : Filtration n} {f : (r → ℂ) → Filtration n} {N : r → Mat n}
  {z w : r → ℂ} {A : Mat n} {C L : ℝ}

private lemma good_chart (hf : B.Positive F) (hC : 1 < C) :
    ∀ᶠ m in 𝓝 (1 : Mat n), IsUnit m ∧
      hf.ChartAt (push m F) (ball 1 1) ∧
      ‖m‖ * ‖m⁻¹ * hf.lift (push m F)‖ ≤ C := by
  apply (Units.isOpen.eventually_mem isUnit_one).and
    ((hf.chartAt (ball_mem_nhds _ zero_lt_one)).and ?_)
  apply (continuousAt_id.norm.mul
    (((mat_inv_analytic isUnit_one).continuousAt.mul hf.analytic_lift.continuousAt).norm)).eventually
    (ge_mem_nhds ?_)
  simp only [id_eq]
  cases isEmpty_or_nonempty n with
  | inl _ =>
    rw [show (1 : Mat n) = 0 from Subsingleton.elim ..]
    simpa using (zero_lt_one.trans hC)
  | inr _ => simpa [hf.lift_self]

/-- Error charge. -/
private def fee (L y : ℝ) := (1/2 : ℝ)^⌊y/L⌋₊

private lemma fee_pos (L y : ℝ) : 0 < fee L y := by unfold fee; positivity

namespace LogTube

private def Bound (d : B.LogTube N f F) (z w : r → ℂ) (t : ℝ) :=
  ∀ A, d.Frame z A → ∃ g, ‖g-1‖ ≤ t ∧ untwist N f w = push (A*g) F

private lemma Bound.mono {d : B.LogTube N f F} {t u : ℝ}
    (h : d.Bound z w t) (le : t ≤ u) : d.Bound z w u := fun A hA =>
  let ⟨g,hg,e⟩ := h A hA
  ⟨g,hg.trans le,e⟩

variable (d : B.LogTube N f F)

private lemma step_bound (hC : 1 < C) :
    ∃ L > (0 : ℝ), ∀ᶠ z in deep r, ∀ i a, ‖a‖ ≤ L + 1 →
      ∀ w t, d.Bound (z + Pi.single i a) w t →
        d.Bound z w (fee L (z i).im + C * t) := by
  let hf := d.variation.ref
  obtain ⟨δ,hδ,_,h⟩ := d.step (eventually_iff.mp (good_chart hf hC))
  let L := 8/δ
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_high 0,eventually_high ((L + 1) * 8 / δ)]
    with z step hz hz' i a ha w t ht A hA
  let y := (z i).im
  have hy : 0 < y := hz i
  let p (b : ℂ) := z + Pi.single i b
  let G b := push A⁻¹ (untwist N f (p b))
  have chart (b) (hb : ‖b‖ ≤ δ * y) :
      High 0 (p b) ∧ hf.ChartAt (G b) (ball 1 1) ∧
      ∃ m, IsUnit m ∧ ‖m‖ * ‖m⁻¹ * hf.lift (G b)‖ ≤ C ∧
        d.Frame (p b) (A*m) ∧ G b = push m F := by
    obtain ⟨hp,m,⟨hm,c,r⟩,e⟩ := step A hA i b hb
    have eg : G b = push m F := by
      unfold G p
      rw [e.eqn, ← push_mul, ← mul_assoc, mat_inv_mul hA.unit, one_mul]
    rw [eg]
    exact ⟨hp,c,m,hm,r,e,rfl⟩
  have small : ‖a‖ ≤ δ * y / 8 := ha.trans ((lt_div_iff₀ (by norm_num)).mpr
    ((div_lt_iff₀' hδ).mp (hz' i))).le
  have near : ‖hf.lift (G a) - 1‖ ≤ fee L y := by
    rw [fee, ← one_mul ((1/2)^_)]
    refine many_zeros (by positivity) zero_le_one _ ?_ (f := fun b => hf.lift (G b) - 1)
      ?_ ?_ ?_ small
    · apply (Nat.floor_le (by positivity)).trans
      unfold L
      exact le_of_eq (by field_simp)
    · intro b hb
      obtain ⟨hp,c,_⟩ := chart b (mem_closedBall_zero_iff.mp hb)
      have ap : AnalyticAt ℂ p b :=
        analyticAt_const.add ((ContinuousLinearMap.single ℂ (fun _ : r => ℂ) i).analyticAt _)
      have fg : FramedAt G b :=
        ((d.framed hp).comp ap).push analyticAt_const (mat_inv_unit hA.unit)
      exact ((fg.lift c).sub analyticAt_const).differentiableAt.differentiableWithinAt
    · intro b hb
      have hm := (chart b (mem_sphere_zero_iff_norm.mp hb).le).2.1.mem
      rw [mem_ball, dist_eq_norm] at hm
      exact hm.le
    · intro j _
      unfold G p
      rw [d.periodic_nat hz,hA.eqn, ← push_mul, mat_inv_mul hA.unit,push_one,hf.lift_self,sub_self]
  obtain ⟨_,c,m,hm,cost,hp,eg⟩ := chart a (small.trans (by linarith only [mul_pos hδ hy]))
  obtain ⟨x,hx,e⟩ := ht _ hp
  let s := m⁻¹ * hf.lift (G a)
  have fix : push s F = F := by
    unfold s
    rw [push_mul,c.push,eg, ← push_mul,mat_inv_mul hm,push_one]
  refine ⟨m*x*s, ?_, by rw [← mul_assoc, ← mul_assoc A m,push_mul _ s,fix,e]⟩
  have eq : m * s = hf.lift (G a) := by unfold s; rw [← mul_assoc,mat_mul_inv hm,one_mul]
  rw [show m*x*s - 1 = (hf.lift (G a)-1) + m*(x-1)*s by rw [mul_sub,mul_one,sub_mul,eq]; abel]
  refine (norm_add_le ..).trans (add_le_add near ?_)
  refine (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right (norm_mul_le m _) (norm_nonneg s)).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul cost hx (norm_nonneg _) (by linarith)

end LogTube

/-! ## Paying in the largest unfinished spot -/

private def Track (w z : ℂ) : Prop :=
  z.im ≤ w.im ∧ |z.re - w.re| ≤ 1

private def owed (L : ℝ) (w z : ℂ) : ℝ :=
  if z = w then 0 else fee L z.im

private def fuel (L : ℝ) (w z : ℂ) : ℕ :=
  if z = w then 0 else ⌊w.im/L⌋₊ + 1 - ⌊z.im/L⌋₊

private lemma owed_nonneg (L : ℝ) (w z : ℂ) : 0 ≤ owed L w z := by
  unfold owed; split
  · exact le_rfl
  · exact (fee_pos ..).le

private lemma advance (hL : 0 < L) {w z : ℂ} (hz : 0 ≤ z.im) (h : Track w z) (ne : z ≠ w) :
    ∃ a : ℂ, ‖a‖ ≤ L + 1 ∧ z.im ≤ (z+a).im ∧ Track w (z+a) ∧
      2 * owed L w (z+a) ≤ owed L w z ∧ fuel L w (z+a) < fuel L w z := by
  have mono := Nat.floor_mono (div_le_div_of_nonneg_right h.1 hL.le)
  rcases le_or_gt w.im (z.im + L) with le|lt
  · refine ⟨w-z,?_, by rw [add_sub_cancel]; exact h.1,
      by simp [Track], by simpa [owed,ne] using (fee_pos L z.im).le, ?_⟩
    · have re := abs_le.mp h.2
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [Complex.sub_re,Complex.sub_im, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.1)]
      linarith [h.2]
    · simp [fuel,ne]; omega
  · let a := Complex.I * L
    have ay : (z+a).im = z.im + L := by simp [a]
    have al : (z+a).im < w.im := ay.trans_lt lt
    have ne' : z+a ≠ w := fun e => al.ne (congrArg _ e)
    have e : ⌊(z+a).im/L⌋₊ = ⌊z.im/L⌋₊ + 1 := by
      rw [ay, add_div, div_self hL.ne', Nat.floor_add_one (by positivity)]
    refine ⟨a, by simp [a,abs_of_pos hL], by linarith, ⟨al.le,by simpa [a] using h.2⟩,?_,?_⟩
    · rw [owed,owed,ite_eq_right ne',ite_eq_right ne,fee,fee,e,pow_succ]
      linarith
    · rw [fuel,fuel,ite_eq_right ne',ite_eq_right ne,e]
      omega

private def pot (L : ℝ) (w z : r → ℂ) := ∑ i, owed L (w i) (z i)
private def budget (L : ℝ) (w z : r → ℂ) := ∑ i, fuel L (w i) (z i)
private def cost (r : Type) [Fintype r] := 1 + (4 * ((Fintype.card r : ℝ)+1))⁻¹

private lemma cost_gt (r : Type) [Fintype r] : 1 < cost r :=
  lt_add_of_pos_right _ (by positivity)

private lemma advance_pi (hL : 0 < L) {c : ℝ} (hc : 0 ≤ c)
    (hz : High c z) (h : ∀ j, Track (w j) (z j)) (ne : z ≠ w) :
    ∃ i a, ‖a‖ ≤ L + 1 ∧
      let p := z + Pi.single i a
      High c p ∧ (∀ j, Track (w j) (p j)) ∧ budget L w p < budget L w z ∧
      fee L (z i).im + cost r * (4 * pot L w p) ≤ 4 * pot L w z := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (fun j => owed L (w j) (z j))
    ⟨k,Finset.mem_univ k⟩
  let e := owed L (w i) (z i)
  have he : 0 < e := lt_of_lt_of_le (by rw [owed,ite_eq_right hk]; exact fee_pos ..)
    (hm k (Finset.mem_univ _))
  have hi : z i ≠ w i := fun eq => he.ne' (ite_eq_left eq)
  obtain ⟨a,ha,ay,at',ae,af⟩ := advance hL (hc.trans (hz i).le) (h i) hi
  let p := z + Pi.single i a
  have pi : p i = z i + a := by simp [p]
  have pj j (hne : j ≠ i) : p j = z j := by simp [p,hne]
  refine ⟨i,a,ha,fun j => ?_,fun j => ?_,?_,?_⟩
  · change c < (p j).im
    by_cases hji : j = i
    · rw [hji,pi]; exact (hz i).trans_le ay
    · rw [pj j hji]; exact hz j
  · change Track (w j) (p j)
    by_cases hji : j = i
    · rw [hji,pi]; exact at'
    · rw [pj j hji]; exact h j
  · change budget L w p < _
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by rw [pi]; exact af⟩
    by_cases hji : j = i
    · rw [hji,pi]; exact af.le
    · rw [pj j hji]
  · have old : pot L w z ≤ (Fintype.card r : ℝ) * e := by
      simpa [pot] using Finset.sum_le_sum hm
    have drop : pot L w p ≤ pot L w z - e/2 := by
      have eq : pot L w p - pot L w z = owed L (w i) (z i + a) - e := by
        rw [pot,pot, ← Finset.sum_sub_distrib, Finset.sum_eq_single i,pi]
        · intro j _ hne; rw [pj j hne,sub_self]
        · simp
      change 2 * _ ≤ e at ae
      linarith only [eq,ae]
    have extra : (4 * ((Fintype.card r : ℝ)+1))⁻¹ * (4 * pot L w p) ≤ e := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith only [drop,old,he]
    rw [← (show e = fee L (z i).im by exact ite_eq_right hi),cost]
    change e + _ * (4 * pot L w p) ≤ _
    linarith only [extra,drop]

namespace LogTube

variable (d : B.LogTube N f F)

private lemma track_bound :
    ∃ L > (0 : ℝ), ∀ᶠ z in deep r, ∀ w, (∀ j, Track (w j) (z j)) →
      d.Bound z w (4 * pot L w z) := by
  obtain ⟨L,hL,h⟩ := d.step_bound (cost_gt r)
  obtain ⟨c,hc⟩ := eventually_deep_iff.mp h
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_high (max 0 c)] with z hz w hw
  induction z using (measure (budget L w)).wf.induction with
  | h z ih =>
    by_cases ne : z = w
    · subst z
      intro A ha
      refine ⟨1, ?_, by rw [ha.eqn,mul_one]⟩
      rw [sub_self,norm_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => owed_nonneg ..)
    obtain ⟨i,a,ha,hp,hpw,less,paid⟩ := advance_pi hL (le_max_left ..) hz hw ne
    exact (hc z (hz.mono (le_max_right ..)) i a ha w _ (ih _ less hp hpw)).mono paid

omit [DecidableEq r] [Fintype r] in
private lemma exists_track (hy : ∀ i, (z i).im ≤ (w i).im) :
    ∃ p, qexp p = qexp w ∧ ∀ i, Track (p i) (z i) := by
  let d i := (z i).re - (w i).re
  refine ⟨fun i => w i + ⌊d i⌋, qexp_eq_iff.mpr fun _ => ⟨_,rfl⟩,fun i => ⟨by simpa using hy i,?_⟩⟩
  rw [Complex.add_re,Complex.intCast_re, ← sub_sub]
  exact (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le

/-- In normalized coordinates, untwisting all future periods yields a
small translate of the reference flag. -/
lemma future {U : Set (Mat n)} (hu : U ∈ 𝓝 1) :
    ∀ᶠ z in deep r, ∀ A, d.Frame z A →
      ∀ w : r → ℂ, (∀ i, (z i).im ≤ (w i).im) →
        ∃ g ∈ U, untwist N f w = push (A*g) F := by
  obtain ⟨L,hL,h⟩ := d.track_bound
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  have small : Tendsto (fun z => 4 * ∑ i, fee L (z i).im) (deep r) (𝓝 0) := by
    have t (i : r) : Tendsto (fun z => fee L (z i).im) (deep r) (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).comp
        (tendsto_nat_floor_atTop.comp ((deep_im i).atTop_div_const hL))
    simpa using (tendsto_finsetSum Finset.univ fun i _ => t i).const_mul 4
  filter_upwards [h, eventually_high 0, small.eventually (gt_mem_nhds hε)]
    with z hz hz0 hs A hA w hy
  obtain ⟨p,e,hp⟩ := exists_track hy
  obtain ⟨g,hg,eg⟩ := hz p hp A hA
  have eq := d.periodic (fun i => (hz0 i).trans_le (hp i).1)
    (fun i => (hz0 i).trans_le (hy i)) e
  refine ⟨g,he ?_,eq.symm.trans eg⟩
  rw [mem_ball,dist_eq_norm]
  refine hg.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)) hs)
  intro i _
  unfold owed
  split
  · exact (fee_pos ..).le
  · exact le_rfl

end LogTube
end Pairing
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
