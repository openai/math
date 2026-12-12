module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Basic
import OAI.NumberTheory.Transcendence.Curves.Localization.Schottky
import OAI.Analysis.Harmonic.Composition
import OAI.NumberTheory.Transcendence.Schanuel.DiskExit.Lattice
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Stopping disks with a barrier

Main result: `StoppingDisks.of_estimates`. We use the existing planar exit
disk lemma (`DiskExit`) and Subharmonic theory. To stop not quite at boundary
but still reach an open target, we give a criterion via a nonnegative
continuous superharmonic barrier dominating 1 on all bad exits.
It suffices for the two settings needed here:

* exiting a truncated punctured line, with a logarithmic barrier;
* cutting a disk again to enforce further running constraints:
  combine a barrier for those with a Poisson extension of the
  previous boundary penalty.
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Metric Set Real InnerProductSpace

local notation "D" => closedBall (0 : ℂ) 1

private lemma level {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ}
    (hf : ContinuousOn f K) (a : ℝ) : IsCompact {z ∈ K | f z ≤ a} :=
  hK.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic) inter_subset_left

private lemma stop {K U : Set ℂ} {x : ℂ} {V test : ℂ → ℝ} {r ε : ℝ}
    (hK : IsCompact K) (ho : IsOpen U) (hu : U ⊆ K) (hx : x ∈ U)
    (hv : Subharmonic (-V) K) (hv0 : ∀ z ∈ K, 0 ≤ V z) (he : V x < ε)
    (hc : ContinuousOn test K)
    (hedge : ∀ z ∈ K, z ∉ U → V z < 1 → test z < r) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g D ∧ g 0 = x ∧ MapsTo g D U ∧
      ∃ q : C(Circle, ℝ), (∀ z, 0 ≤ q z) ∧ (∫ z, q z ∂circleMeasure) < ε ∧
        ∀ z, q z < 1 → test (g z) < r := by
  let δ := (ε - V x) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr he)
  have cv : ContinuousOn V K := by simpa using hv.continuousOn.neg
  have nne : Uᶜ.Nonempty := (nonempty_compl.mpr hK.ne_univ).mono (compl_subset_compl.mpr hu)
  let d z := infDist z Uᶜ ^ 2
  have cd : Continuous d := (continuous_infDist_pt _).pow _
  let L := {z ∈ {w ∈ K | V w ≤ 1 - δ} | (-test) z ≤ -r}
  have hL : IsCompact L :=
    level (level hK cv _) (hc.neg.mono inter_subset_left) _
  have hp : ∀ z ∈ L, 0 < d z := by
    rintro z ⟨⟨hz, hzv⟩, hzt⟩
    refine pow_pos ((ho.isClosed_compl.notMem_iff_infDist_pos nne).mp fun hz' => ?_) _
    exact (hedge z hz hz' (hzv.trans_lt (sub_lt_self _ hd))).not_ge (neg_le_neg_iff.mp hzt)
  obtain ⟨c, hc0, hcl⟩ := hL.exists_forall_le' cd.continuousOn hp
  obtain ⟨g, hg, h0, hm, hav⟩ :=
    DiskExit.approx.escape_of_bounded ho (hK.isBounded.subset hu) x hx (c * δ) (mul_pos hc0 hd)
  let w z := c⁻¹ • d (g z)
  let q z := V (g z) + δ + w z
  have cw : ContinuousOn w D :=
    (continuousOn_const (c := c⁻¹)).smul (cd.comp_continuousOn hg.continuousOn)
  have hmk : MapsTo g D K := hm.mono_right hu
  have cvg : ContinuousOn (fun z => V (g z)) D := cv.comp hg.continuousOn hmk
  have cq : ContinuousOn q D := (cvg.add continuousOn_const).add cw
  have cm (z : Circle) : g z ∈ K := hmk (sphere_subset_closedBall z.property)
  have pw (z) : 0 ≤ w z := mul_nonneg (by positivity) (sq_nonneg _)
  refine ⟨g, hg, h0, hm, ⟨_, (cq.mono sphere_subset_closedBall).domRestrict⟩, ?_, ?_, ?_⟩
  · exact fun z => add_nonneg (add_nonneg (hv0 _ (cm z)) hd.le) (pw _)
  · apply lt_of_eq_of_lt (avg_eq_integral_one q).symm
    have ci {s : ℂ → ℝ} (h : ContinuousOn s D) :=
      (h.mono sphere_subset_closedBall).circleIntegrable zero_le_one
    unfold q
    have ha : ContinuousOn (fun z => V (g z) + δ) D := cvg.add continuousOn_const
    rw [circleAverage_fun_add (ci ha) (ci cw),
      circleAverage_fun_add (ci cvg) (ci continuousOn_const), circleAverage_const]
    have ht := (hv.comp_analytic hg hmk).le_avg one_pos
    rw [show (-V) ∘ g = (-1 : ℝ) • (fun z => V (g z)) from
          funext fun z => (neg_one_smul ℝ _).symm,
      circleAverage_smul, Pi.smul_apply, h0, smul_eq_mul, smul_eq_mul] at ht
    have : circleAverage w 0 1 < δ := by
      rw [circleAverage_fun_smul, smul_eq_mul, inv_mul_lt_iff₀ hc0]
      exact hav
    linarith only [this, ht, show δ = (ε - V x) / 2 from rfl]
  · intro z hz
    change V (g z) + δ + w z < 1 at hz
    by_contra! hn
    have : 1 ≤ w z := by
      rw [show w z = c⁻¹ * d (g z) from rfl, le_inv_mul_iff₀ hc0, mul_one]
      exact hcl _ ⟨⟨cm z, by linarith only [hz, pw z]⟩, neg_le_neg hn⟩
    linarith only [hz, hd, this, hv0 _ (cm z)]

private lemma pay (q : C(Circle, ℝ)) (hq : ∀ z, 0 ≤ q z) :
    ∃ P : ℂ → ℝ, Subharmonic (-P) D ∧ (∀ z ∈ D, 0 ≤ P z) ∧
      P 0 = (∫ z, q z ∂circleMeasure) ∧ ∀ z : Circle, P z = q z := by
  classical
  let u z := if h : z ∈ sphere 0 1 then q ⟨z, h⟩ else 0
  have ue : (fun z : Circle => u z) = ⇑q :=
    funext fun z => dite_eq_left z.property
  have cu : ContinuousOn u (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : Circle => u z)
    exact ue.symm ▸ q.continuous
  have hp : Subharmonic (-(poisson u 0 1)) D := Subharmonic.harmonic (poisson.continuousOn cu).neg (by
    rw [interior_closedBall _ one_ne_zero]
    exact (poisson.harmonic cu).neg)
  have doneQ (z : Circle) : poisson u 0 1 z = q z :=
    (poisson.of_sphere z.property).trans (congrFun ue z)
  refine ⟨_, hp, fun z hz => ?_, ?_, doneQ⟩
  · refine neg_nonpos.mp (hp.le_const_closedBall one_pos (fun w hw => ?_) z hz)
    exact neg_nonpos.mpr ((hq _).trans_eq (doneQ ⟨w, hw⟩).symm)
  · rw [poisson.center cu one_pos, avg_eq_integral_one, ue]

private lemma cut {p : Bool → ℂ} {H B ε : ℝ} {x t : ℂ} {f : ℂ → ℂ}
    (hf : Returns p H B ε x t f)
    (V : ℂ → ℝ) (cv : ContinuousOn V D) (hvn : ∀ z ∈ D, 0 ≤ V z)
    (h0 : V 0 < 1) (hv : Subharmonic (-V) {z ∈ D | V z ≤ 1}) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g D ∧ g 0 = 0 ∧ MapsTo g D (ball 0 1) ∧
      (∀ z ∈ D, V (g z) < 1) ∧ Returns p H B (ε + V 0) x t (f ∘ g) := by
  obtain ⟨q, hq, hav, hhit⟩ := hf.hit
  obtain ⟨P, hp, hpn, hp0, hpeq⟩ := pay q hq
  let U := {z ∈ ball 0 1 | V z < 1}
  let K := {z ∈ D | V z ≤ 1}
  have ho : IsOpen U :=
    (cv.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hu : U ⊆ K := fun z hz => ⟨ball_subset_closedBall hz.1, hz.2.le⟩
  have hs : K ⊆ D := inter_subset_left
  have hps : Subharmonic (-(P + V)) K := by
    rw [neg_add]
    exact (hp.mono hs).add hv
  have he : (P + V) 0 < ε + V 0 := by simpa only [Pi.add_apply, hp0, add_lt_add_iff_right]
  have edge z (hz : z ∈ K) (hz' : z ∉ U) (hc : (P + V) z < 1) :
      dist (f z) t < exp (-4.25 * H) := by
    rw [Pi.add_apply] at hc
    have h1 : V z < 1 := (le_add_of_nonneg_left (hpn _ hz.1)).trans_lt hc
    have h2 : P z < 1 := (le_add_of_nonneg_right (hvn _ hz.1)).trans_lt hc
    have hsph : z ∈ sphere 0 1 :=
      le_antisymm (mem_closedBall.mp hz.1) (le_of_not_gt fun h => hz' ⟨h, h1⟩)
    exact hhit ⟨z, hsph⟩ ((hpeq _).symm.trans_lt h2)
  obtain ⟨g, hg, hg0, hm, hb⟩ :=
    stop (level (isCompact_closedBall ..) cv _) ho hu ⟨mem_ball_self one_pos, h0⟩
      hps (fun z hz => add_nonneg (hpn _ hz.1) (hvn _ hz.1)) he
      ((continuous_id.dist (continuous_const (y := t))).comp_continuousOn
        (hf.analytic.continuousOn.mono hs)) edge
  have hmd : MapsTo g D D := hm.mono_right (hu.trans hs)
  refine ⟨g, hg, hg0, fun _ hz => (hm hz).1, fun z hz => (hm hz).2, ?_⟩
  exact ⟨hf.analytic.comp hg hmd, by simp [hg0, hf.center],
    fun _ hz => hf.core _ (hmd hz), fun _ hz => hf.avoid _ (hmd hz), hb⟩

private abbrev ld (p z : ℂ) := log (dist z p)

private lemma harm_ld (p : ℂ) {K : Set ℂ} (h : ∀ z ∈ K, 0 < dist z p) :
    HarmonicOnNhd (ld p) K := by
  unfold ld
  simp_rw [dist_eq_norm]
  exact fun z hz => (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
    (sub_ne_zero.mpr (dist_pos.mp (h z hz)))

private lemma ld_upper {x t p z : ℂ} {A H : ℝ} (ha : 0 ≤ A * H) (hh : 1 ≤ H)
    (ht : dist x t ≤ exp (A * H)) (hp : dist x p ≤ exp (A * H))
    (hz : -4.75 * H ≤ ld t z) (hzt : 0 < dist z t) (hzp : 0 < dist z p) :
    ld p z ≤ ld t z + (A + 7) * H := by
  let y := ld t z + (A + 7) * H
  apply (log_le_iff_le_exp hzp).mpr
  have hp' : exp (A * H) ≤ exp (y - 2) := exp_le_exp.mpr (by dsimp [y]; linarith)
  have hz' : dist z t ≤ exp (y - 2) :=
    (log_le_iff_le_exp hzt).mp (by dsimp [y, ld]; linarith)
  calc
    _ ≤ dist z t + dist t x + dist x p :=
      (dist_triangle z x p).trans (by gcongr; exact dist_triangle z t x)
    _ ≤ 3 * exp (y - 2) := by rw [dist_comm t x]; linarith
    _ ≤ exp 2 * exp (y - 2) := by gcongr; linarith [add_one_le_exp 2]
    _ = exp y := by rw [← exp_add, add_sub_cancel]

private def pot (p : Bool → ℂ) (t : ℂ) (A H : ℝ) :=
  (3:ℝ) • ld t + (fun _ => (3 * A + 30) * H) - ld (p false) - ld (p true)

private lemma pot_bound {x t z : ℂ} {p : Bool → ℂ} {A H : ℝ}
    (ha : 0 ≤ A * H) (hh : 1 ≤ H)
    (hx : Clear p (A * H) x) (ht : dist x t ≤ exp (A * H))
    (hzt : exp (-4.75 * H) ≤ dist z t) (hzp : ∀ i, 0 < dist z (p i)) (i) :
    |ld (p i) z| ≤ pot p t A H z := by
  have hz := (exp_pos _).trans_le hzt
  have hl : -4.75 * H ≤ ld t z := (le_log_iff_exp_le hz).mpr hzt
  have hf j := ld_upper ha hh ht (hx j).2 hl hz (hzp j)
  simp only [pot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases i <;> exact abs_le.mpr ⟨by linarith [hf true, hf false], by linarith [hf true, hf false]⟩

private lemma pot_small {x t : ℂ} {p : Bool → ℂ} {A H : ℝ}
    (hx : Clear p (A * H) x) (ht : dist x t ≤ exp (A * H)) (hxt : 0 < dist x t) :
    pot p t A H x ≤ (8 * A + 30) * H := by
  have l i : -(A * H) ≤ ld (p i) x :=
    (le_log_iff_exp_le (dist_pos.mpr (hx.ne i))).mpr (hx i).1
  have u : ld t x ≤ A * H := (log_le_iff_le_exp hxt).mpr ht
  simp only [pot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [u, l false, l true]

private lemma base (p : Bool → ℂ) {A B H ε : ℝ} (ha : 1 ≤ A) (hab : A < B) (hh : 1 ≤ H)
    (hb : 8 * A + 30 < B * ε) (he : 0 < ε)
    (x t : ℂ) (hx : Clear p (A * H) x) (ht : dist x t ≤ exp (A * H)) :
    ∃ f, Returns p H B ε x t f := by
  have hp := zero_lt_one.trans_le hh
  have hah := mul_pos (zero_lt_one.trans_le ha) hp
  have habh := mul_lt_mul_of_pos_right hab hp
  have hbh := hah.trans habh
  have hr : exp (-4.75 * H) < exp (-4.25 * H) := exp_lt_exp.mpr (by linarith)
  by_cases close : dist x t ≤ exp (-4.75 * H)
  · exact ⟨fun _ => x, analyticOnNhd_const, rfl, fun _ _ => hx.mono habh.le,
      fun _ _ => min_le_left .., 0, by simp, by simpa, fun _ _ => close.trans_lt hr⟩
  let r := exp (-4.75 * H)
  let K := {z | r ≤ dist z t ∧ Clear p (B * H) z}
  let U := {z | r < dist z t ∧
    ∀ i, exp (-(B * H)) < dist z (p i) ∧ dist z (p i) < exp (B * H)}
  have cd (a : ℂ) : Continuous (fun z => dist z a) := continuous_id.dist continuous_const
  have hK : IsCompact K := by
    refine (isCompact_closedBall (p false) (exp (B * H))).of_isClosed_subset
      ?_ (fun z hz => (hz.2 false).2)
    unfold K Clear
    rw [ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_const (cd _)).inter (isClosed_iInter fun i =>
      (isClosed_le continuous_const (cd _)).inter (isClosed_le (cd _) continuous_const))
  have ho : IsOpen U := by
    unfold U
    rw [ofPred_and, ofPred_forall]
    exact (isOpen_lt continuous_const (cd _)).inter (isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (cd _)).inter (isOpen_lt (cd _) continuous_const))
  have hu : U ⊆ K :=
    fun _ hz => ⟨hz.1.le, fun i => ⟨(hz.2 i).1.le, (hz.2 i).2.le⟩⟩
  have hxu : x ∈ U :=
    ⟨lt_of_not_ge close, fun i =>
      ⟨(exp_lt_exp.mpr (neg_lt_neg habh)).trans_le (hx i).1,
        (hx i).2.trans_lt (exp_lt_exp.mpr habh)⟩⟩
  have post z (hz : z ∈ K) := (exp_pos _).trans_le hz.1
  have pos z (hz : z ∈ K) i := dist_pos.mpr (hz.2.ne i)
  let V := (B * H)⁻¹ • pot p t A H
  have harm : HarmonicOnNhd V K := by
    have hl i := harm_ld (p i) (fun z hz => pos z hz i)
    exact ((((harm_ld _ post).const_smul.add (harmonicOnNhd_const _)).sub
      (hl false)).sub (hl true)).const_smul
  have pb z (hz : z ∈ K) := pot_bound hah.le hh hx ht hz.1 (pos z hz)
  have hpos z (hz : z ∈ K) : 0 ≤ V z :=
    mul_nonneg (inv_nonneg.mpr hbh.le) ((abs_nonneg _).trans (pb z hz false))
  have hsmall : V x < ε := by
    refine (inv_mul_lt_iff₀ hbh).mpr ((pot_small hx ht (post _ (hu hxu))).trans_lt ?_)
    rw [mul_right_comm B]
    exact mul_lt_mul_of_pos_right hb hp
  have edge z (hz : z ∈ K) (hz' : z ∉ U) (hv : V z < 1) : dist z t < exp (-4.25 * H) := by
    have hb' : pot p t A H z < B * H := by simpa using (inv_mul_lt_iff₀ hbh).mp hv
    by_contra! hn
    refine hz' ⟨hr.trans_le hn, fun i => ?_⟩
    obtain ⟨l, u⟩ := abs_lt.mp ((pb z hz i).trans_lt hb')
    exact ⟨(lt_log_iff_exp_lt (pos z hz i)).mp l, (log_lt_iff_lt_exp (pos z hz i)).mp u⟩
  obtain ⟨g, hg, h0, hm, hq⟩ := stop hK ho hu hxu (Subharmonic.harmonicOnNhd harm.neg)
    hpos hsmall (cd t).continuousOn edge
  exact ⟨g, hg, h0, fun _ hz => (hu (hm hz)).2,
    fun _ hz => (min_le_right ..).trans (hu (hm hz)).1, hq⟩

public theorem StoppingDisks.of_estimates : StoppingDisks := by
  refine ⟨?_, DiskReturn.cut⟩
  intro A ha ε he
  obtain ⟨B, hb⟩ := exists_gt (max A ((8 * A + 30) / ε))
  obtain ⟨hab, hb⟩ := max_lt_iff.mp hb
  exact ⟨B, ha.trans hab.le, fun p H hh =>
    DiskReturn.base p ha hab hh ((div_lt_iff₀ he).mp hb) he⟩

/-! ## Cylinder -/

open Filter
open scoped Topology

public theorem Returns.congr {p : Bool → ℂ} {H B ε : ℝ} {x t : ℂ} {f g : ℂ → ℂ}
    (h : Returns p H B ε x t f)
    (he : ∀ z ∈ D, g =ᶠ[𝓝 z] f) : Returns p H B ε x t g := by
  have e z hz := (he z hz).self_of_nhds
  obtain ⟨q, hp, ha, hq⟩ := h.hit
  refine ⟨fun z hz => (h.analytic z hz).congr (he z hz).symm,
    (e 0 (by simp)).trans h.center, ?_, ?_, q, hp, ha, ?_⟩
  · intro z hz; rw [e z hz]; exact h.core z hz
  · intro z hz; rw [e z hz]; exact h.avoid z hz
  · intro z hz; rw [e z (sphere_subset_closedBall z.property)]; exact hq z hz

public theorem thicken {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    {S : Set ℂ} (ho : IsOpen S) (hm : MapsTo f D S) :
    ∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R) ∧ MapsTo f (ball 0 R) S := by
  let U := {z | AnalyticAt ℂ f z ∧ f z ∈ S}
  have hu : D ⊆ interior U := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr ((hf z hz).eventually_analyticAt.and
      ((hf z hz).continuousAt (ho.mem_nhds (hm hz))))
  obtain ⟨δ, hd, h⟩ := (isCompact_closedBall ..).exists_thickening_subset_open
    isOpen_interior hu
  rw [thickening_closedBall hd zero_le_one] at h
  exact ⟨δ + 1, by linarith, fun _ hz => (interior_subset (h hz)).1,
    fun _ hz => (interior_subset (h hz)).2⟩

public theorem liftLog {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticOnNhd ℂ f D)
    (hn : ∀ z ∈ D, f z ≠ 0) (hx : Complex.exp x = f 0) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u D ∧ u 0 = x ∧
      ∀ z ∈ D, Complex.exp ∘ u =ᶠ[𝓝 z] f := by
  obtain ⟨R, hr, ha, hm⟩ := thicken hf isOpen_compl_singleton (fun z hz => hn z hz)
  have hs : D ⊆ ball 0 R := closedBall_subset_ball hr
  obtain ⟨g, hg, he, -⟩ := Curves.Kernel.Disc.exists_log (one_pos.trans hr)
    ha.differentiableOn (fun z hz => hm hz)
  refine ⟨fun z => x - g 0 + g z, analyticOnNhd_const.add
    ((hg.analyticOnNhd isOpen_ball).mono hs), sub_add_cancel .., fun z hz => ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (hs hz)] with w hw
  have hz0 : (0 : ℂ) ∈ D := by simp
  rw [Function.comp_apply, Complex.exp_add, Complex.exp_sub, hx, he 0 (hs hz0),
    div_self (hn _ hz0), one_mul, he w hw]

private lemma real_clear (D' : ℝ) (z : ℂ) :
    Clear 0 D' (Complex.exp z) ↔ |z.re| ≤ D' := by
  simp [Clear, Complex.norm_exp, abs_le]

private lemma re_bound {w : ℂ} {L : ℝ} (h : |w.re| ≤ L) :
    ‖w‖ ^ 2 ≤ 2 * L ^ 2 - (w ^ 2).re := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq w, Complex.mul_re]
  nlinarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2]

private lemma choose_large {A y : ℝ} (ha : 1 ≤ A) (hy : 0 < y) :
    ∃ B, A ≤ B ∧ 2 * A ^ 2 + 1 < B ^ 2 * y := by
  obtain ⟨B, h⟩ := exists_gt (max A ((2 * A ^ 2 + 1)/y))
  obtain ⟨hab, hb⟩ := max_lt_iff.mp h
  exact ⟨B, hab.le, (div_lt_iff₀ hy).mp
    (hb.trans_le (by nlinarith [ha.trans_lt hab]))⟩

public theorem CylinderReturns.of_estimates (w : StoppingDisks) : CylinderReturns := by
  intro ε he
  obtain ⟨A, ha, hA⟩ := w.base 2 (by norm_num) (ε / 2) (by positivity)
  obtain ⟨B, hab, hb⟩ := choose_large ha (y := min (ε / 2) 1) (by positivity)
  refine ⟨B, ha.trans hab, fun H hh x t hx ht => ?_⟩
  have hr := (Complex.abs_re_le_norm x).trans hx
  have hc := (real_clear _ x).mpr (hr.trans (show H ≤ 2 * H by linarith))
  have hd : dist (Complex.exp x) t ≤ exp (2 * H) := calc
    _ ≤ ‖Complex.exp x‖ + ‖t‖ := dist_le_norm_add_norm ..
    _ ≤ exp H + exp H := add_le_add (by
      rw [Complex.norm_exp]; exact exp_le_exp.mpr (abs_le.mp hr).2) ht
    _ ≤ _ := by
      rw [two_mul, exp_add, ← two_mul]
      gcongr
      linarith [add_one_le_exp H]
  obtain ⟨f, hf⟩ := hA 0 H hh _ _ hc hd
  obtain ⟨u, hu, h0, hu'⟩ := liftLog hf.analytic
    (fun z hz => (hf.core z hz).ne false) hf.center.symm
  have hret := hf.congr hu'
  let V z := ((B * H)^2)⁻¹ * (2 * (A * H)^2 - (u z ^ 2).re)
  have harm : HarmonicOnNhd V D :=
    ((harmonicOnNhd_const _).sub (fun z hz => ((hu z hz).pow 2).harmonicAt_re)).const_smul
  have hh0 := zero_lt_one.trans_le hh
  have hb0 := mul_pos (zero_lt_one.trans_le (ha.trans hab)) hh0
  have hvb z (hz : z ∈ D) := re_bound ((real_clear _ _).mp (hret.core z hz))
  have hvn z (hz : z ∈ D) : 0 ≤ V z :=
    mul_nonneg (by positivity) ((sq_nonneg _).trans (hvb z hz))
  have hv : V 0 < min (ε / 2) 1 := by
    apply (inv_mul_lt_iff₀ (sq_pos_of_pos hb0)).mpr
    rw [h0]
    calc
      _ ≤ (2 * A ^ 2 + 1) * H ^ 2 := by
        have : -(x ^ 2).re ≤ H ^ 2 := (neg_le_abs _).trans
          ((Complex.abs_re_le_norm _).trans (by rw [norm_pow]; gcongr))
        linarith only [this]
      _ < _ := by rw [mul_pow B, mul_right_comm]; gcongr
  obtain ⟨hve, hv1⟩ := lt_min_iff.mp hv
  obtain ⟨g, hg, hg0, hm, hgv, hfin⟩ := w.cut hret V harm.continuousOn hvn hv1
    ((Subharmonic.harmonicOnNhd harm.neg).mono inter_subset_left)
  have hmd := hm.mono_right ball_subset_closedBall
  refine ⟨u ∘ g, hu.comp hg hmd, by simpa [hg0], ?_, hfin.mono (by gcongr) (by linarith)⟩
  intro z hz
  apply le_of_sq_le_sq _ hb0.le
  refine (hvb _ (hmd hz)).trans ?_
  simpa using ((inv_mul_lt_iff₀ (sq_pos_of_pos hb0)).mp (hgv z hz)).le

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn
