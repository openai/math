module

public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Viscosity test for the maximum principle

Rather than the Dirichlet problem or sub-mean inequality, we test the
absence of touching upper bounds by real parts of holomorphic functions
with error negative quadratic. We can test locally; the corresponding
(non-strict) maximum principle then holds on each compact region.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open Metric Set Filter Topology
open scoped ComplexConjugate

/-- Local viscosity test. -/
@[expose] def NoCap (f : ℂ → ℝ) (z : ℂ) : Prop :=
  ∀ (g : ℂ → ℂ) (δ : ℝ), 0 < δ →
    f z = (g z).re →
    (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w ∧ f w ≤ (g w).re - δ * dist w z ^ 2) →
    False

variable {f : ℂ → ℝ} {z : ℂ} {g : ℂ → ℂ} {s : Set ℂ}

lemma NoCap.max_principle (hf : ∀ z ∈ interior s, NoCap f z)
    (hs : IsCompact s) (cf : ContinuousOn f s) (hg : DifferentiableOn ℂ g s)
    (bd : ∀ z ∈ frontier s, f z ≤ (g z).re) (hz : z ∈ s) :
    f z ≤ (g z).re := by
  by_contra! h
  obtain ⟨y,_,hy⟩ := hs.exists_isMaxOn ⟨z,hz⟩ (f := fun w => ‖w‖^2) (by fun_prop)
  obtain ⟨δ,δp,small⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ‖y‖^2 < f z - (g z).re := by
    have d := sub_pos.mpr h
    refine ⟨(f z - (g z).re) / (‖y‖^2 + 1), by positivity, ?_⟩
    field_simp; linarith
  obtain ⟨x,hx,u⟩ := hs.exists_isMaxOn ⟨z,hz⟩
    (f := fun w => f w - (g w).re + δ * ‖w‖^2)
    ((cf.sub (Complex.continuous_re.comp_continuousOn hg.continuousOn)).add (by fun_prop))
  have ix : x ∈ interior s := by
    by_contra n
    have v := u hz
    change f z - _ + _ ≤ f x - _ + _ at v
    linarith [v, bd x ⟨subset_closure hx,n⟩, mul_le_mul_of_nonneg_left (hy hx) δp.le,
      mul_nonneg δp.le (sq_nonneg ‖z‖)]

  apply hf x ix (fun w => (f x : ℂ) + (g w - g x) - (2 * δ) * (conj x * (w-x))) δ δp (by simp)
  filter_upwards [isOpen_interior.mem_nhds ix] with w iw
  have dg := (hg w (interior_subset iw)).differentiableAt (mem_interior_iff_mem_nhds.mp iw)
  refine ⟨by fun_prop, ?_⟩
  have v := u (interior_subset iw)
  rw [dist_eq_norm]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at v ⊢
  linarith only [v]

lemma NoCap.max_const (hf : ∀ z ∈ interior s, NoCap f z)
    (hs : IsCompact s) (cf : ContinuousOn f s) {d : ℝ}
    (bd : ∀ z ∈ frontier s, f z ≤ d) (hz : z ∈ s) :
    f z ≤ d :=
  NoCap.max_principle (g := fun _ => d) hf hs cf (by fun_prop) bd hz

/-- Test circles in a fixed neighborhood. -/
lemma NoCap.of_disk (s : Set ℂ) (hs : s ∈ 𝓝 z)
    (h : ∀ r : ℝ, 0 < r → closedBall z r ⊆ s → ∀ b : ℂ → ℂ,
      DifferentiableOn ℂ b (closedBall z r) →
      (∀ w ∈ sphere z r, f w ≤ (b w).re) → f z ≤ (b z).re) : NoCap f z := by
  intro g δ d eq t
  obtain ⟨r,p,k⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hs t)
  specialize h r p (fun w hw => (k hw).1) (fun w => g w - ((δ*r^2 : ℝ) : ℂ))
    (fun w hw => (k hw).2.1.differentiableWithinAt.sub_const _)
    (fun w hw => by
      rw [Complex.sub_re, Complex.ofReal_re, ← mem_sphere.mp hw]
      exact (k (sphere_subset_closedBall hw)).2.2)
  rw [Complex.sub_re, Complex.ofReal_re, eq] at h
  linarith [show 0 < δ*r^2 by positivity]

lemma NoCap.approx (hs : s ∈ 𝓝 z)
    (h : ∀ ε : ℝ, 0 < ε → ∃ f' : ℂ → ℝ, ContinuousOn f' s ∧
      (∀ w ∈ interior s, NoCap f' w) ∧ f z ≤ f' z ∧ (∀ w ∈ s, f' w ≤ f w + ε)) :
    NoCap f z := by
  refine of_disk s hs ?_
  intro r p sub b db bd
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨f',c,n,a,bnd⟩ := h ε e
  apply a.trans
  refine max_principle (s := closedBall z r) (g := fun w => b w + ε)
    (fun w iw => n w (interior_mono sub iw))
    (isCompact_closedBall ..) (c.mono sub) (db.add_const _) ?_ (mem_closedBall_self p.le)
  rw [frontier_closedBall z p.ne']
  intro w hw
  exact (bnd w (sub (sphere_subset_closedBall hw))).trans (add_le_add (bd w hw) le_rfl)

lemma disk_re {r : ℝ} (p : 0 < r) (dg : DifferentiableOn ℂ g (closedBall z r))
    (bd : ∀ w ∈ sphere z r, (g w).re ≤ 0) : (g z).re ≤ 0 := by
  rw [← Real.exp_le_one_iff, ← Complex.norm_exp]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := closedBall z r) isBounded_closedBall
    ⟨dg.cexp, by simpa using dg.cexp.continuousOn⟩ _
    (subset_closure (mem_closedBall_self p.le))
  rw [frontier_closedBall z p.ne']
  intro w hw
  simpa [Complex.norm_exp] using bd w hw

lemma disk_norm {r : ℝ} (p : 0 < r) (dg : DifferentiableOn ℂ g (closedBall z r))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E}
    (df : DifferentiableOn ℂ F (closedBall z r))
    (bd : ∀ w ∈ sphere z r, ‖F w‖ ≤ (g w).re) :
    ‖F z‖ ≤ (g z).re := by
  obtain ⟨l,n,e⟩ := exists_dual_vector'' ℂ (F z)
  have k := disk_re p ((l.differentiable.comp_differentiableOn df).sub dg) (by
    intro w hw
    rw [Pi.sub_apply, Function.comp_apply, Complex.sub_re, sub_nonpos]
    exact (Complex.re_le_norm _).trans ((l.le_opNorm (F w)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) n).trans (bd w hw))))
  simpa [Complex.sub_re, e] using k

end OAI.NumberTheory.Langlands.Price

namespace OAI.NumberTheory.Langlands.Price

open Metric Set Filter Topology

variable {u : Set ℂ} {f : ℂ → ℝ}

private lemma NoCap.escape {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    (op : IsOpen u) (cf : ContinuousOn f u) (hf : ∀ z ∈ u, NoCap f z)
    (b : ι → ℂ → ℂ)
    (db : ∀ i, DifferentiableOn ℂ (b i) u)
    (mb : ∀ z ∈ u, Monotone (fun i => (b i z).re))
    (compact : ∀ i, IsCompact (closure {z ∈ u | (b i z).re < f z}))
    (bad : ∀ i, ∃ z ∈ u, (b i z).re < f z) :
    ∃ x ∈ frontier u, ∀ i, x ∈ closure {z ∈ u | (b i z).re < f z} := by
  let s i := {z ∈ u | (b i z).re < f z}
  let t i := closure (s i) ∩ frontier u
  have c i : IsCompact (t i) := (compact i).inter_right isClosed_frontier
  have a : Antitone t := by
    intro i j le
    exact inter_subset_inter
      (closure_mono fun z hz => ⟨hz.1,(mb z hz.1 le).trans_lt hz.2⟩) (Subset.refl _)
  have nonempty i : (t i).Nonempty := by
    by_contra n
    have sub : closure (s i) ⊆ u := by
      intro z hz
      by_contra q
      exact n ⟨z,hz,closure_mono (show s i ⊆ u from fun _ h => h.1) hz,
        fun h => q (interior_subset h)⟩
    obtain ⟨z,hz,w⟩ := bad i
    refine w.not_ge (NoCap.max_principle (s := closure (s i))
      (fun _ h => hf _ (sub (interior_subset h)))
      (compact i) (cf.mono sub) ((db i).mono sub) ?_ (subset_closure ⟨hz,w⟩))
    intro x hx
    by_contra! v
    have xu := sub (isClosed_closure.frontier_subset hx)
    have un := op.mem_nhds xu
    apply hx.2
    rw [mem_interior_iff_mem_nhds]
    have l := ((Complex.continuous_re.comp_continuousOn (db i).continuousOn
      x xu).continuousAt un).eventually_lt (ContinuousWithinAt.continuousAt (cf x xu) un) v
    filter_upwards [un,l] with y hy yl
    exact subset_closure ⟨hy,yl⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t a.directed_ge nonempty c fun i => (c i).isClosed
  rw [mem_iInter] at hx
  exact ⟨x,(hx (Classical.arbitrary _)).2,fun i => (hx i).1⟩

private abbrev upperPlane := {z : ℂ | 0 < z.im}

private lemma lift_im {z : ℂ} (hz : 0 < z.im) : 1 ≤ ‖z + Complex.I‖ := by
  have b := Complex.im_le_norm (z + Complex.I)
  rw [Complex.add_im, Complex.I_im] at b
  linarith

private lemma tiny_coeff (a : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ * a ≤ ε := by
  refine ⟨ε / (|a| + 1), by positivity, ?_⟩
  field_simp
  linarith [le_abs_self a]

private lemma pole (x : ℝ) (z : ℂ) {ε : ℝ} (e : 0 < ε) (M : ℝ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g upperPlane ∧
      (∀ w ∈ upperPlane, 0 ≤ (g w).re) ∧
      (g z).re ≤ ε ∧
      ∀ᶠ w in 𝓝[upperPlane] (x : ℂ), M ≤ (g w).re := by
  let h w := Complex.log (w - x + Complex.I) - Complex.log (w - x)
  obtain ⟨δ,d,b⟩ := tiny_coeff (h z).re e
  have im w (hw : w ∈ upperPlane) : 0 < (w-x).im := by simpa using (show 0 < w.im from hw)
  have p w (hw : w ∈ upperPlane) := (im w hw).trans_le (Complex.im_le_norm _)
  have re w : ((δ : ℂ) * h w).re = δ *
      (Real.log ‖w - x + Complex.I‖ - Real.log ‖w-x‖) := by simp [Complex.mul_re,h, Complex.log_re]
  refine ⟨fun w => δ * h w, ?_,?_, by simpa [Complex.mul_re],?_⟩
  · exact ((((differentiableOn_id.sub_const (x : ℂ)).add_const Complex.I).clog
        (fun w hw => Or.inr (by dsimp; linarith [show 0 < w.im from hw]))).sub
        ((differentiableOn_id.sub_const _).clog (fun w hw => Or.inr (im w hw).ne'))).const_mul _
  · intro w hw
    rw [re]
    refine mul_nonneg d.le (sub_nonneg.mpr (Real.log_le_log (p w hw)
      (le_of_sq_le_sq ?_ (norm_nonneg _))))
    have pos := im w hw
    generalize (w - (x : ℂ)) = v at *
    simp [Complex.sq_norm,Complex.normSq_apply]
    linarith
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (x : ℂ) (Real.exp_pos (-(M/δ))))] with w hw bw
    rw [re, ← div_le_iff₀' d]
    linarith [Real.log_nonneg (lift_im (im w hw)),
      (Real.log_le_iff_le_exp (p w hw)).mpr (show ‖w-x‖ ≤ Real.exp (-(M/δ)) by
        simpa [dist_eq_norm] using (mem_ball.mp bw).le)]

/-- Bounded-above maximum principle on the upper half-plane with countably
many boundary exceptions. -/
lemma NoCap.halfPlane (hu : u = {z | 0 < z.im}) (cf : ContinuousOn f u)
    (hf : ∀ z ∈ u, NoCap f z)
    {d M : ℝ} (b : ∀ z ∈ u, f z ≤ M)
    {s : Set ℝ} (hs : s.Countable)
    (bd : ∀ x ∉ s, ∀ r > d, ∀ᶠ z in 𝓝[u] (x : ℂ), f z ≤ r)
    {z : ℂ} (hz : z ∈ u) : f z ≤ d := by
  subst u
  classical
  by_contra! bad
  obtain ⟨r,dr,rp⟩ := exists_between bad
  let h w := Complex.log (w + Complex.I)
  have gap : 0 < (f z - r)/3 := by linarith
  obtain ⟨δ,pos,tiny⟩ := tiny_coeff (h z).re gap
  have hp w (hw : w ∈ upperPlane) : 0 ≤ δ * (h w).re := by
    unfold h; rw [Complex.log_re]
    exact mul_nonneg pos.le (Real.log_nonneg (lift_im hw))
  have := hs.to_subtype
  obtain ⟨ε,e,sum⟩ := (Set.to_countable (univ : Set s)).exists_pos_forall_sum_le gap
  choose g dg gp small near using fun x : s => pole x z (e x) (M-r)
  let a (t : Finset s) w := (r : ℂ) + δ * h w + ∑ x ∈ t, g x w
  have re t w : (a t w).re = r + δ * (h w).re + ∑ x ∈ t, (g x w).re := by
    simp [a, Complex.mul_re, Complex.re_sum]
  have op : IsOpen upperPlane := isOpen_lt continuous_const Complex.continuous_im
  have da t : DifferentiableOn ℂ (a t) upperPlane := by
    have dh : DifferentiableOn ℂ h upperPlane :=
      (differentiableOn_id.add_const _).clog fun w hw => Or.inr (by
        dsimp; linarith [show 0 < w.im from hw])
    exact ((differentiableOn_const _).add (dh.const_mul _)).add
      (DifferentiableOn.fun_sum fun x _ => dg x)
  have mono w (hw : w ∈ upperPlane) : Monotone (fun t => (a t w).re) := by
    intro i j le
    dsimp only
    rw [re,re]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg le
      (fun x _ _ => gp x w hw))
  have c t : IsCompact (closure {w ∈ upperPlane | (a t w).re < f w}) := by
    refine (isCompact_closedBall (-Complex.I) (Real.exp ((M-r)/δ))).closure_of_subset ?_
    rintro w ⟨hw,v⟩
    simp only [re,h,Complex.log_re] at v
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add,
      ← Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (lift_im hw)), le_div_iff₀ pos]
    linarith [b w hw, Finset.sum_nonneg (s := t) (fun x _ => gp x w hw)]
  obtain ⟨x,fx,cluster⟩ := escape op cf hf a da mono c (fun t => ⟨z,hz,by
    rw [re]
    have := (Finset.sum_le_sum (fun x _ => small x)).trans (sum t (subset_univ _))
    linarith⟩)
  have xe : x.im = 0 := by
    refine le_antisymm (le_of_not_gt fun v => fx.2 (mem_interior_iff_mem_nhds.mpr (op.mem_nhds v))) ?_
    exact closure_minimal (fun z w => (show (0:ℝ) < z.im from w).le)
      (isClosed_le continuous_const Complex.continuous_im) fx.1
  let y := x.re
  have ex : (y : ℂ) = x := Complex.ext rfl xe.symm
  have vanish (t : Finset s) (l : ∀ᶠ w in 𝓝[upperPlane] (y : ℂ), f w ≤ (a t w).re) : False := by
    rw [ex, eventually_nhdsWithin_iff] at l
    obtain ⟨w,⟨hw,lt⟩,j⟩ :=
      ((mem_closure_iff_frequently.mp (cluster t)).and_eventually l).exists
    exact lt.not_ge (j hw)
  by_cases n : y ∈ s
  · let k : s := ⟨y,n⟩
    apply vanish {k}
    filter_upwards [near k,self_mem_nhdsWithin] with w v hw
    rw [re, Finset.sum_singleton]
    linarith [hp w hw,b w hw]
  · apply vanish ∅
    filter_upwards [bd y n r dr,self_mem_nhdsWithin] with w v hw
    rw [re, Finset.sum_empty]
    linarith [hp w hw]

end OAI.NumberTheory.Langlands.Price
