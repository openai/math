module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFuture
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import OAI.NumberTheory.Transcendence.Geo.An.Hadamard

/-!
# Extension across the corner

We finish the analytic extension theorem by applying the displacement
bound with one fixed normalization for removal, then in all variable
normalizations for positivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Matrix Filter Topology Metric
open scoped Matrix.Norms.Operator

variable {r : Type} [Fintype r]

/-- No puncture coordinates are zero. -/
private def Off (q : r → ℂ) : Prop := ∀ i, q i ≠ 0

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma fill_mean {R M : ℝ} (hR : 0 < R) {g : ℂ → E}
    (hc : ContinuousAt g 0) (hs : ∀ z ∈ sphere 0 R, ContinuousAt g z)
    (h : ∀ z ∈ closedBall 0 R, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ g w ∧ ‖g w‖ ≤ M) :
    Real.circleAverage g 0 R = g 0 := by
  let u z := limUnder (𝓝[≠] z) g
  have eq z (hz : ContinuousAt g z) : u z = g z :=
    (hz.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have diff z (hz : z ∈ closedBall (0 : ℂ) R) : DifferentiableAt ℂ u z := by
    have ev := eventually_nhdsWithin_iff.mp (h z hz)
    refine ((Complex.differentiableOn_update_limUnder_of_bddAbove
      (eventually_iff.mp ev) (fun w hw => (hw.1 hw.2).1.differentiableWithinAt)
      ⟨M, by rintro _ ⟨w,hw,rfl⟩; exact (hw.1 hw.2).2⟩).differentiableAt ev).congr_of_eventuallyEq ?_
    filter_upwards [ev] with w hw
    by_cases e : w = z
    · simp [e,u]
    · rw [Function.update_of_ne e]; exact eq _ (hw e).1.continuousAt
  have d : DiffContOnCl ℂ u (ball 0 |R|) := by
    rw [abs_of_pos hR]
    exact ⟨fun z hz => (diff z (ball_subset_closedBall hz)).differentiableWithinAt,
      fun z hz => (diff z (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
  rw [← eq 0 hc, ← d.circleAverage]
  apply Real.circleAverage_congr_sphere
  rw [abs_of_pos hR]; exact fun z hz => (eq z (hs z hz)).symm

private lemma remove_corner {M : ℝ} {g : (r → ℂ) → E}
    (h : ∀ᶠ q in 𝓝 0, Off q → AnalyticAt ℂ g q ∧ ‖g q‖ ≤ M) :
    ∃ u, AnalyticAt ℂ u 0 ∧ ∀ᶠ q in 𝓝 0, Off q → u q = g q := by
  obtain ⟨ε,hε,h⟩ := Metric.nhds_basis_ball.eventually_iff.mp h
  let R := ε/2
  have hR : 0 < R := half_pos hε
  let s := ball (0 : r → ℂ) R
  have hs : s ∈ 𝓝 0 := ball_mem_nhds _ hR
  let p (q : r → ℂ) (z : ℂ) := q + z • (1 : r → ℂ)
  have pi q z i : p q z i = q i + z := by simp [p]
  have ap q z : AnalyticAt ℂ (p q) z := by unfold p; fun_prop
  have small {q} (hq : q ∈ s) {z} (hz : z ∈ closedBall (0 : ℂ) R) :
      p q z ∈ ball (0 : r → ℂ) ε := by
    rw [mem_ball_zero_iff,pi_norm_lt_iff hε]
    intro i
    rw [pi]
    exact (norm_add_le ..).trans_lt (by
      have := (norm_le_pi_norm q i).trans_lt (mem_ball_zero_iff.mp hq)
      exact (add_lt_add_of_lt_of_le this (mem_closedBall_zero_iff.mp hz)).trans_eq (add_halves _))
  have edge {q} (hq : q ∈ s) {z} (hz : z ∈ sphere (0 : ℂ) R) : AnalyticAt ℂ g (p q z) := by
    refine (h (small hq (sphere_subset_closedBall hz)) ?_).1
    intro i
    rw [pi]
    intro e
    have := (norm_le_pi_norm q i).trans_lt (mem_ball_zero_iff.mp hq)
    rw [eq_neg_of_add_eq_zero_left e,norm_neg,mem_sphere_zero_iff_norm.mp hz] at this
    exact lt_irrefl _ this
  refine ⟨fun q => Real.circleAverage (fun z => g (p q z)) 0 R,?_,?_⟩
  · unfold Real.circleAverage
    simp only [← Complex.coe_smul]
    refine analyticAt_const.smul (Analytic.analyticAt_intervalIntegral hs ?_ ?_)
    · rintro ⟨q,t⟩ ⟨hq,_⟩
      exact ((edge hq (circleMap_mem_sphere 0 hR.le t)).continuousAt.comp
        (f := fun x : (r → ℂ) × ℝ => p x.1 (circleMap 0 R x.2)) (by unfold p; fun_prop)).continuousWithinAt
    · exact fun q hq t _ => (edge hq (circleMap_mem_sphere 0 hR.le t)).comp (f := fun x => p x (circleMap 0 R t)) (by unfold p; fun_prop)
  · filter_upwards [hs] with q hq off
    have eq : p q 0 = q := by simp [p]
    refine (fill_mean (M := M) hR (g := fun z => g (p q z)) ?_ ?_ ?_).trans (congrArg _ eq)
    · exact ((h (small hq (mem_closedBall_self hR.le)) (eq.symm ▸ off)).1.comp
        (ap q 0)).continuousAt
    · exact fun z hz => ((edge hq hz).comp (ap q z)).continuousAt
    · intro z hz
      have pb : ∀ᶠ w in 𝓝 z, p q w ∈ ball 0 ε :=
        (ap q z).continuousAt.eventually (isOpen_ball.eventually_mem (small hq hz))
      have off' : ∀ᶠ w in 𝓝[≠] z, Off (p q w) :=
        eventually_all.mpr fun i =>
          ((show ∀ᶠ w in cofinite, w ≠ -(q i) by simp [eventually_cofinite]).filter_mono (nhdsNE_le_cofinite _)).mono fun w hw => by
            rw [pi]
            exact fun e => hw (eq_neg_of_add_eq_zero_right e)
      filter_upwards [pb.filter_mono nhdsWithin_le_nhds,off'] with w bw ow
      exact ⟨((h bw ow).1.comp (ap q w)).differentiableAt,(h bw ow).2⟩

end

variable {z q : r → ℂ}

local notation "τ" => (2 * Real.pi * Complex.I)

omit [Fintype r] in
private lemma off_exp (z : r → ℂ) : Off (qexp z) := fun _ => Complex.exp_ne_zero _

private lemma exp_section (z : r → ℂ) :
    ∃ p : (r → ℂ) → r → ℂ, AnalyticAt ℂ p (qexp z) ∧ p (qexp z) = z ∧
      ∀ᶠ q in 𝓝 (qexp z), qexp (p q) = q := by
  have hn := off_exp z
  refine ⟨fun q i => z i + τ⁻¹ * Complex.log (q i / qexp z i),?_,?_,?_⟩
  · rw [analyticAt_pi_iff]
    intro i
    exact analyticAt_const.add (analyticAt_const.mul
      ((((ContinuousLinearMap.proj i : (r → ℂ) →L[ℂ] ℂ).analyticAt _).div analyticAt_const
        (hn i)).clog (by simp [hn i])))
  · funext i; simp [hn i]
  · have off : ∀ᶠ q in 𝓝 (qexp z), Off q :=
      eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_ne (hn i)
    filter_upwards [off] with q hq
    funext i
    rw [qexp_apply, mul_add, Complex.exp_add, mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero,
      Complex.exp_log (div_ne_zero (hq i) (hn i)), ← qexp_apply,mul_div_cancel₀ _ (hn i)]

private lemma qexp_diff [DecidableEq r] (z : r → ℂ) (i : r) :
    fderiv ℂ qexp z (Pi.single i 1) = Pi.single i (qexp z i * τ) := by
  have d : HasFDerivAt (𝕜 := ℂ) qexp (ContinuousLinearMap.pi (fun j =>
      qexp z j • (τ • ContinuousLinearMap.proj j))) z :=
    hasFDerivAt_pi.mpr fun j => by
      exact ((τ • ContinuousLinearMap.proj j : (r → ℂ) →L[ℂ] ℂ).hasFDerivAt).cexp (x:=z)
  rw [d.fderiv]
  ext j
  by_cases h : j = i <;> simp [h]

/-- Approach q through Off, keeping nonzero coordinates fixed. -/
private lemma approx_off (q : r → ℂ) :
    ∃ p : ℂ → r → ℂ, Tendsto p (𝓝[≠] 0) (𝓝 q) ∧ (∀ᶠ a in 𝓝[≠] 0, Off (p a)) ∧
      ∀ R : r → ℝ, (∀ i, 0 < R i) → (∀ i, ‖q i‖ ≤ R i) →
        ∀ᶠ a in 𝓝[≠] 0, ∀ i, ‖p a i‖ ≤ R i := by
  refine ⟨fun a i => if q i = 0 then a else q i, tendsto_pi_nhds.mpr fun i => ?_,?_,?_⟩
  · split_ifs with h
    · rw [h]; exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with a ha i
    beta_reduce
    split
    · exact ha
    · assumption
  · intro R hR hq
    rw [eventually_all]
    intro i
    beta_reduce
    split_ifs
    · simp_rw [← mem_closedBall_zero_iff]
      exact mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (hR i))
    · exact Eventually.of_forall fun _ => hq i

namespace Pairing

variable [DecidableEq r] {n : Type} [DecidableEq n] [Fintype n]
  {B : Pairing n} {F : Filtration n} {f : (r → ℂ) → Filtration n} {N : r → Mat n}

namespace LogTube

/-- Analytic frame for the untwisted extension around 0. -/
private structure Ext (_d : B.LogTube N f F) (u : (r → ℂ) → Mat n) : Prop where
  hol : AnalyticAt ℂ u 0
  unit : IsUnit (u 0)
  eqn : ∀ᶠ z in deep r, untwist N f z = push (u (qexp z)) F

variable (d : B.LogTube N f F)

omit [DecidableEq r] in
private lemma descend {P : (r → ℂ) → Prop} (h : ∀ᶠ z in deep r, P (qexp z)) :
    ∀ᶠ q in 𝓝 0, Off q → P q := by
  obtain ⟨_, hs, sub⟩ := h
  filter_upwards [hs] with q hq off
  obtain ⟨z,rfl,_⟩ := exists_qexp off
  exact sub (a := z) hq

private lemma anchor {V : Set (Mat n)} (hv : V ∈ 𝓝 1) :
    ∃ A : Mat n, IsUnit A ∧ ∀ᶠ z in deep r,
      d.variation.ref.ChartAt (push A⁻¹ (untwist N f z)) V := by
  obtain ⟨c,h⟩ := eventually_deep_iff.mp (d.future
    (eventually_iff.mp (d.variation.ref.chartAt hv)))
  obtain ⟨w,hw⟩ := high_nonempty (r := r) (max 0 c)
  obtain ⟨A,ha⟩ := d.frame (hw.mono (le_max_left ..))
  have ev : ∀ᶠ z in deep r, ∀ i, (w i).im ≤ (z i).im :=
    eventually_all.mpr fun i => (deep_im i).eventually (eventually_ge_atTop _)
  refine ⟨A,ha.unit,ev.mono fun z hz => ?_⟩
  obtain ⟨g,hg,e⟩ := h _ (hw.mono (le_max_right ..)) A ha z hz
  rw [e, ← push_mul, ← mul_assoc, mat_inv_mul ha.unit,one_mul]
  exact hg

private lemma exists_ext : ∃ u, d.Ext u := by
  obtain ⟨R,hR,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Units.isOpen.mem_nhds (isUnit_one (M := Mat n)))
  obtain ⟨A,hA,h⟩ := d.anchor (closedBall_mem_nhds _ hR)
  let hf := d.variation.ref
  let b (q : r → ℂ) := Classical.epsilon fun z => High 0 z ∧ qexp z = q
  let L z := hf.lift (push A⁻¹ (untwist N f z))
  let g := L ∘ b
  have eq {z} (hz : High 0 z) : g (qexp z) = L z := by
    have hb : High 0 (b (qexp z)) ∧ qexp (b (qexp z)) = qexp z :=
      Classical.epsilon_spec (p := fun y => High 0 y ∧ qexp y = qexp z) ⟨z,hz,rfl⟩
    rw [show g (qexp z) = L (b (qexp z)) from rfl]
    unfold L
    rw [d.periodic hb.1 hz hb.2]
  have mem : ∀ᶠ q in 𝓝 0, Off q → AnalyticAt ℂ g q ∧ g q ∈ closedBall 1 R := by
    apply descend
    filter_upwards [eventually_high 0,h] with z hz c
    refine ⟨?_, by rw [eq hz]; exact c.mem⟩
    obtain ⟨p,ap,ep,hp⟩ := exp_section z
    have aL : AnalyticAt ℂ L z :=
      ((d.framed hz).push analyticAt_const (mat_inv_unit hA)).lift c
    rw [← ep] at aL
    apply (aL.comp ap).congr
    filter_upwards [hp,ap.continuousAt.eventually
      ((isOpen_high 0).eventually_mem (ep.symm ▸ hz))] with q e hq
    exact (eq hq).symm.trans (congrArg g e)
  obtain ⟨v,av,ev⟩ := remove_corner (g := g) (M := R + ‖(1:Mat n)‖)
    (mem.mono fun q hq off => ⟨(hq off).1,
      (norm_le_norm_add_norm_sub 1 (g q)).trans (by
        have := (hq off).2
        rw [mem_closedBall,dist_eq_norm] at this
        rw [norm_sub_rev]; linarith only [this])⟩)
  refine ⟨fun q => A * v q, analyticAt_const.mul av, hA.mul (sub ?_),?_⟩
  · obtain ⟨p,t,off,_⟩ := approx_off (r := r) 0
    apply isClosed_closedBall.mem_of_tendsto (av.continuousAt.tendsto.comp t)
    filter_upwards [t.eventually ev,t.eventually mem,off] with a e ha oa
    rw [Function.comp_apply,e oa]
    exact (ha oa).2
  · filter_upwards [eventually_high 0,h,tendsto_qexp.eventually ev] with z hz c e
    rw [e (off_exp _), eq hz,push_mul,c.push, ← push_mul,mat_mul_inv hA,push_one]

namespace Ext

variable {d} {u : (r → ℂ) → Mat n}

private lemma local_good (e : d.Ext u) : ∀ᶠ q in 𝓝 0, AnalyticAt ℂ u q ∧ IsUnit (u q) :=
  e.hol.eventually_analyticAt.and (e.hol.continuousAt.eventually (Units.isOpen.eventually_mem e.unit))

private lemma pos (e : d.Ext u) :
    ∀ᶠ z in deep r, ∀ q, (∀ i, ‖q i‖ ≤ ‖qexp z i‖) →
      B.Positive (push (shift N z) (push (u q) F)) := by
  obtain ⟨S,hS,U,hU,sub⟩ := mem_nhds_prod_iff.mp
    ((continuous_mul.tendsto ((1 : Mat n),1)).eventually (by
      rw [one_mul]
      exact d.variation.ref.near) |> eventually_iff.mp)
  obtain ⟨c,hc⟩ := eventually_deep_iff.mp e.eqn
  obtain ⟨ε,hε,small⟩ := Metric.nhds_basis_ball.eventually_iff.mp e.local_good
  filter_upwards [d.future hU,eventually_high 0,eventually_high c,
    tendsto_qexp.eventually (ball_mem_nhds _ hε)] with z hz hz0 hzc hzε q hq
  obtain ⟨A,ha⟩ := d.frame hz0
  obtain ⟨p,t,off,bound⟩ := approx_off q
  have qb : q ∈ ball 0 ε :=
    mem_ball_zero_iff.mpr ((pi_norm_lt_iff hε).mpr fun i => (hq i).trans_lt
      ((norm_le_pi_norm _ i).trans_lt (mem_ball_zero_iff.mp hzε)))
  let v x := A⁻¹ * (u q * (u x)⁻¹) * A
  obtain ⟨aq,uq⟩ := small qb
  have vq : v q = 1 := by unfold v; rw [mat_mul_inv uq,mul_one,mat_inv_mul ha.unit]
  have cv : ContinuousAt v q :=
    (continuousAt_const.mul
      (continuousAt_const.mul ((mat_inv_analytic uq).comp aq).continuousAt)).mul continuousAt_const
  obtain ⟨a,ha0,hab,pa,vpa⟩ := (off.and ((bound _ (fun i =>
    norm_pos_iff.mpr (off_exp z i)) hq).and
    ((t.eventually (isOpen_ball.eventually_mem qb)).and
      ((cv.tendsto.comp t).eventually (vq.symm ▸ eventually_iff.mpr hS))))).exists
  obtain ⟨w,ew,_⟩ := exists_qexp ha0
  have hw i : (z i).im ≤ (w i).im := by
    have := hab i
    rwa [← ew,norm_qexp,norm_qexp,Real.exp_le_exp,neg_le_neg_iff,
      mul_le_mul_iff_right₀ (by positivity)] at this
  obtain ⟨g,hg,eg⟩ := hz A ha w hw
  rw [hc w (fun i => (hzc i).trans_le (hw i)),ew] at eg
  have hp : B.Positive (push (v (p a) * g) F) := sub (a := (_,g)) ⟨vpa,hg⟩
  have hp' := hp.push (Gauge.isom ha)
  unfold v at hp'
  rwa [← push_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_assoc _ A A⁻¹, mat_mul_inv ha.unit, mul_one,mul_assoc _ A,
    push_mul _ (A*g), ← eg, ← push_mul,mul_assoc,mul_assoc,mat_inv_mul (small pa).2,
    mul_one,push_mul] at hp'

private lemma period (e : d.Ext u) :
    ∀ᶠ z in deep r, f z = push (shift N z) (push (u (qexp z)) F) := by
  filter_upwards [e.eqn] with z hz
  rw [← hz,retwist]

private def connection (N : r → Mat n) (u : (r → ℂ) → Mat n) (i : r) (q : r → ℂ) :=
  (u q)⁻¹ * (fderiv ℂ u q (Pi.single i (q i * τ)) + N i * u q)

private lemma lowers_off (e : d.Ext u) :
    ∀ᶠ q in 𝓝 0, Off q → ∀ i, Lowers (connection N u i q) F := by
  obtain ⟨c,hc⟩ := eventually_deep_iff.mp e.period
  apply descend
  filter_upwards [eventually_high 0,eventually_high c,
    tendsto_qexp.eventually e.local_good] with z hz zc good i p v hv
  let m := shift N * (u ∘ qexp)
  have a := analytic_shift N z
  have b := good.1.comp (analytic_qexp z)
  have am : AnalyticAt ℂ m z := a.mul b
  have sec : H.VHS.IsSection f z p (mvEval v ∘ m) := by
    refine ⟨((mvEval v).analyticAt _).comp am,?_⟩
    filter_upwards [(isOpen_high c).mem_nhds zc] with x hx
    rw [hc x hx, ← push_mul]
    exact mulVec_mem_push _ hv
  have h := section_lowers (isOpen_high 0) hz d.tube.pos d.tube.horiz sec (Pi.single i 1)
  erw [fderiv_comp z (mvEval v).differentiableAt am.differentiableAt,
    (mvEval v).fderiv,ContinuousLinearMap.comp_apply] at h
  unfold m at h
  erw [fderiv_mul' a.differentiableAt b.differentiableAt,
    fderiv_comp z good.1.differentiableAt (analytic_qexp z).differentiableAt,
    _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply,
    d.logs.shift_diff,qexp_diff,pencil_single,one_smul,hc z zc] at h
  change (_ * _ + shift N z * N i * u (qexp z)) *ᵥ v ∈ _ at h
  rw [mul_assoc _ (N i), ← mul_add, ← mulVec_mulVec,mulVec_mem_push_iff (shift_unit ..),
    mem_push_iff good.2,mulVec_mulVec] at h
  exact h

private lemma lowers (e : d.Ext u) :
    ∀ᶠ q in 𝓝 0, ∀ i, q i = 0 → Lowers (N i) (push (u q) F) := by
  filter_upwards [e.local_good,eventually_eventually_nhds.mpr e.lowers_off]
    with q good h i hi p
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨a,t,off,_⟩ := approx_off q
  have c : ContinuousAt (connection N u i) q :=
    ((mat_inv_analytic good.2).comp good.1).continuousAt.mul
      ((good.1.fderiv.continuousAt.clm_apply (((ContinuousLinearMap.single ℂ (fun _ : r => ℂ) i).continuous.comp
          ((continuous_apply i).mul continuous_const)).continuousAt)).add
        (continuousAt_const.mul good.1.continuousAt))
  have mem : connection N u i q *ᵥ v ∈ F (p-1) :=
    (F (p-1)).closed_of_finiteDimensional.mem_of_tendsto
      (((mvEval v).continuous.continuousAt.comp c).tendsto.comp t)
      (((t.eventually h).and off).mono fun _ j => j.1 j.2 i p v hv)
  rw [connection,hi,zero_mul,Pi.single_zero,map_zero,zero_add, ← mulVec_mulVec,
    ← mulVec_mulVec] at mem
  exact (mem_push_iff good.2).mpr mem

private lemma corner (e : d.Ext u) : B.Corner N (fun q => push (u q) F) where
  toLogs := d.logs
  framed := ⟨fun q p => u q * B.P F p * (u q)⁻¹,
    fun _ => (e.hol.mul analyticAt_const).mul ((mat_inv_analytic e.unit).comp e.hol),
    e.local_good.mono fun _ h p => (d.variation.ref.proj p).map h.2⟩
  pos := eventually_deep_iff.mp (e.pos.mono fun z hz q hq =>
    hz q (fun i => (hq i).trans_eq (norm_qexp z i).symm))
  lowers := e.lowers

end Ext
end LogTube
end Pairing

theorem CornerExtension.assemblyStep : CornerExtension := by
  intro r n _ _ _ _ B N f ln t
  obtain ⟨F,v⟩ := t.variation
  have d : B.LogTube N f F := ⟨ln,t,v⟩
  obtain ⟨_,e⟩ := d.exists_ext
  exact ⟨_,e.corner,e.period⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
