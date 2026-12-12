module

public import OAI.NumberTheory.Transcendence.Curves.Localization.Poly
public import Mathlib.MeasureTheory.Integral.CircleAverage
import OAI.NumberTheory.Transcendence.Shared.HullCauchy
import OAI.NumberTheory.Transcendence.Curves.Localization.Schottky
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Cauchy polynomialization

* Global Cauchy formula for a cycle of circles, with a winding number
  condition.
* Polynomial approximation on a subset with varying norms, **not**
  assumed to be locally constant or continuous. We use a low-degree
  extension hypothesis on individual values on the contours; a weighted
  division controls each Cauchy integrand modulo polynomials, and we
  pass to averages by closed convexity.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle

/-! ## Circle averages -/

variable {c : ℂ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]

section

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Pointwise circle average belongs to the closure of any convex
set containing the integrand. -/
public theorem average_closure {ι : Type*} {s : Set (ι → E)} (hs : Convex ℝ s)
    {f : ι → ℂ → E} (hr : 0 ≤ r)
    (hf : ∀ i, ContinuousOn (f i) (sphere c r))
    (hm : ∀ b ∈ sphere c r, (fun i => f i b) ∈ s) :
    (fun i => Real.circleAverage (f i) c r) ∈ closure s := by
  refine mem_closure_iff.mpr fun V ho hV => ?_
  obtain ⟨I, u, hu, sub⟩ := isOpen_pi_iff.mp ho _ hV
  let R : (ι → E) →ₗ[ℝ] (I → E) :=
    { toFun := fun a i => a i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g (b : ℂ) := R (fun i => f i b)
  have cg : ContinuousOn g (sphere c r) := continuousOn_pi.mpr fun i => hf i
  have avg := circleAverage_mem_closure (hs.linear_image R) hr cg
    (fun b hb => ⟨_, hm b hb, rfl⟩)
  have op : IsOpen (univ.pi (fun i : I => u i)) :=
    isOpen_set_pi finite_univ (fun i _ => (hu i i.2).1)
  have mem : Real.circleAverage g c r ∈ univ.pi (fun i : I => u i) := by
    intro i _
    change ContinuousLinearMap.proj (R := ℝ) i (Real.circleAverage g c r) ∈ _
    rw [← ContinuousLinearMap.circleAverage_comp_comm _ (cg.circleIntegrable hr)]
    exact (hu i i.2).2
  obtain ⟨_, ha, a, ha', rfl⟩ := mem_closure_iff.mp avg _ op mem
  exact ⟨a, sub (fun i hi => ha ⟨i,hi⟩ trivial), ha'⟩

end

variable [NormedSpace ℂ E] {V : Set ℂ}

public theorem average_diff [CompleteSpace E]
    (ho : IsOpen V) (hr : 0 ≤ r) {f : ℂ → ℂ → E}
    (hf : ∀ z ∈ V, ContinuousOn (f z) (sphere c r))
    (hd : ∀ b ∈ sphere c r, DifferentiableOn ℂ (fun z => f z b) V)
    {M : ℝ} (hM : ∀ z ∈ V, ∀ b ∈ sphere c r, ‖f z b‖ ≤ M) :
    DifferentiableOn ℂ (fun z => Real.circleAverage (f z) c r) V := by
  classical
  let g (z : ℂ) := if z ∈ V then f z else fun _ => 0
  have cg (z) : ContinuousOn (g z) (sphere c r) := by
    unfold g; split
    · exact hf z ‹_›
    · exact continuousOn_const
  let G (z : ℂ) := Real.circleAverage (g z) c r
  let s := {u : ℂ → E | DifferentiableOn ℂ u V ∧ ∀ z ∈ V, ‖u z‖ ≤ M}
  have hs : Convex ℝ s := by
    rintro u ⟨du,bu⟩ v ⟨dv,bv⟩ a b ha hb hab
    refine ⟨(du.const_smul a).add (dv.const_smul b), fun z hz => ?_⟩
    exact mem_closedBall_zero_iff.mp (convex_closedBall (0:E) M
      (mem_closedBall_zero_iff.mpr (bu z hz))
      (mem_closedBall_zero_iff.mpr (bv z hz)) ha hb hab)
  have : (𝓝[s] G).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (average_closure hs hr cg (fun b hb => ?_))
    exact ⟨(hd b hb).congr (fun z hz => by simp [g,hz]),
      fun z hz => by simpa [g,hz] using hM z hz b hb⟩
  have diff : DifferentiableOn ℂ G V :=
    Disc.holomorphic_of_bounded ho (L := 𝓝[s] G) (F := id) (C := M) self_mem_nhdsWithin
      (fun z _ => (continuous_apply z).continuousWithinAt)
  exact diff.congr fun z hz => by simp [G,g,hz]

/-! ## One contour -/

/-- Positively oriented circle. -/
public structure Loop where
  c : ℂ
  r : ℝ
  pos : 0 < r

namespace Loop

variable (L : Loop)

@[expose] public def rim : Set ℂ := sphere L.c L.r

/-- Index (value on the rim not used). -/
@[expose] public def ind (z : ℂ) : ℂ := if dist z L.c < L.r then 1 else 0

/-- Normalized Cauchy contour integral. -/
@[expose] public def cauchy (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => ((b - L.c) / (b - z)) • f b) L.c L.r

private def regular (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => (b - L.c) • dslope f z b) L.c L.r

variable {f : ℂ → E} {z : ℂ}

private lemma ne (hz : z ∉ L.rim) {b} (hb : b ∈ L.rim) : b ≠ z :=
  fun e => hz (e ▸ hb)

private lemma kernel_cont (hz : z ∉ L.rim) :
    ContinuousOn (fun b => (b - L.c) / (b - z)) L.rim :=
  (continuousOn_id.sub continuousOn_const).div
    (continuousOn_id.sub continuousOn_const)
    (fun _ hb => sub_ne_zero.mpr (L.ne hz hb))

private lemma ind_local (hz : z ∉ L.rim) :
    ∀ᶠ w in 𝓝 z, w ∉ L.rim ∧ L.ind w = L.ind z := by
  rcases lt_or_gt_of_ne (show dist z L.c ≠ L.r from hz) with h | h
  · filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr h)] with w hw
    exact ⟨(mem_ball.mp hw).ne, by simp [ind, h, mem_ball.mp hw]⟩
  · filter_upwards [(isOpen_lt continuous_const (continuous_id.dist
      (continuous_const (y := L.c)))).eventually_mem h] with w hw
    change L.r < dist w L.c at hw
    exact ⟨hw.ne', by simp [ind, h.not_gt, hw.not_gt]⟩

variable [CompleteSpace E]

private lemma avg_kernel (hz : z ∉ L.rim) (a : E) :
    Real.circleAverage (fun b => ((b - L.c) / (b - z)) • a) L.c L.r =
      L.ind z • a := by
  unfold ind
  rcases lt_or_gt_of_ne (show dist z L.c ≠ L.r from hz) with h | h
  · rw [ite_eq_left h, one_smul]
    exact DiffContOnCl.circleAverage_smul_div (f := fun _ => a)
      ⟨differentiableOn_const _, continuousOn_const⟩ (by rwa [abs_of_pos L.pos])
  · rw [ite_eq_right h.not_gt, zero_smul]
    rw [DiffContOnCl.circleAverage]
    · simp
    rw [abs_of_pos L.pos]
    apply DifferentiableOn.diffContOnCl
    refine ((differentiableOn_id.sub_const _).div (differentiableOn_id.sub_const _)
      (fun b hb => sub_ne_zero.mpr (fun e => ?_))).smul (differentiableOn_const _)
    subst b
    exact h.not_ge (closure_ball_subset_closedBall hb)

private lemma regular_eq (hf : ContinuousOn f L.rim) (hz : z ∉ L.rim) :
    L.regular f z = L.cauchy f z - L.ind z • f z := by
  have kc := L.kernel_cont hz
  rw [regular, cauchy, ← L.avg_kernel hz,
    ← Real.circleAverage_fun_sub]
  swap
  · exact (kc.smul hf).circleIntegrable L.pos.le
  swap
  · exact (kc.smul continuousOn_const).circleIntegrable L.pos.le
  apply Real.circleAverage_congr_sphere
  rw [abs_of_pos L.pos]
  intro b hb
  dsimp only
  rw [dslope_of_ne _ (L.ne hz hb), slope_def_module, smul_smul, ← smul_sub, div_eq_mul_inv]

private lemma cauchy_diff (hf : ContinuousOn f L.rim) (hz : z ∉ L.rim) :
    DifferentiableAt ℂ (L.cauchy f) z := by
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (isClosed_sphere.isOpen_compl.mem_nhds hz)
  have cont : ContinuousOn (fun p : ℂ × ℂ => ((p.2 - L.c) / (p.2 - p.1)) • f p.2)
      (closedBall z r ×ˢ L.rim) := by
    exact ((continuousOn_snd.sub continuousOn_const).div
      (continuousOn_snd.sub continuousOn_fst)
      (fun _ hp => sub_ne_zero.mpr (L.ne (sub hp.1) hp.2))).smul
      (hf.comp continuousOn_snd fun _ hp => hp.2)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall ..).prod
    (isCompact_sphere ..)).exists_bound_of_continuousOn cont
  unfold cauchy
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds _ hr)
  refine average_diff isOpen_ball L.pos.le
    (fun w hw => (L.kernel_cont (sub (ball_subset_closedBall hw))).smul hf) ?_
    (fun _ hw _ hb => hM (_,_) ⟨ball_subset_closedBall hw, hb⟩)
  intro b hb
  exact ((differentiableOn_const _).div (differentiableOn_id.const_sub _)
    (fun _ hw => sub_ne_zero.mpr (L.ne (sub (ball_subset_closedBall hw)) hb))).smul
    (differentiableOn_const _)

private lemma regular_diff (ho : IsOpen V) (hf : DifferentiableOn ℂ f V)
    (sub : L.rim ⊆ V) (hz : z ∈ V) :
    DifferentiableAt ℂ (L.regular f) z := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let K := closedBall z r ∪ L.rim
  have hc : IsCompact K := (isCompact_closedBall ..).union (isCompact_sphere ..)
  have hK : K ⊆ V := union_subset hball sub
  have inc : ball z r ⊆ K := subset_union_of_subset_left ball_subset_closedBall _
  have ll : LocallyLipschitzOn K f := by
    intro w hw
    obtain ⟨C,s,hs,h⟩ :=
      (hf.analyticAt (ho.mem_nhds (hK hw))).contDiffAt.exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  obtain ⟨C,hC⟩ := ll.exists_lipschitzOnWith_of_compact hc
  have d (w) (hw : w ∈ V) : DifferentiableOn ℂ (dslope f w) V :=
    (Complex.differentiableOn_dslope (ho.mem_nhds hw)).mpr hf
  unfold regular
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds _ hr)
  refine average_diff isOpen_ball L.pos.le (fun w hw =>
    (continuousOn_id.sub continuousOn_const).smul
      ((d w (hK (inc hw))).continuousOn.mono sub)) ?_ (M := L.r * C) ?_
  · intro b hb
    apply DifferentiableOn.const_smul
    refine ((d b (sub hb)).mono (inc.trans hK)).congr ?_
    intro w _
    rcases eq_or_ne b w with rfl | hne
    · rfl
    · rw [dslope_of_ne _ hne, dslope_of_ne _ hne.symm, slope_comm]
  · intro w hw b hb
    rw [norm_smul, ← dist_eq_norm, mem_sphere.mp hb]
    apply mul_le_mul_of_nonneg_left _ L.pos.le
    rcases eq_or_ne b w with rfl | hne
    · rw [dslope_same]
      exact norm_deriv_le_of_lipschitzOn (mem_of_superset (isOpen_ball.mem_nhds hw) inc) hC
    · rw [dslope_of_ne _ hne, slope_def_module, norm_smul, norm_inv,
        ← dist_eq_norm, inv_mul_le_iff₀ (dist_pos.mpr hne), ← dist_eq_norm, mul_comm]
      exact hC.dist_le_mul b (.inr hb) w (inc hw)

private lemma tendsto_regular (hf : ContinuousOn f L.rim) :
    Tendsto (L.regular f) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨M,hM⟩ := (isCompact_sphere ..).exists_bound_of_continuousOn hf
  have lim := tendsto_dist_right_cocompact_atTop L.c
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop (a := L.r * M)
      (tendsto_atTop_add_const_right _ (-L.r) lim))
  filter_upwards [lim.eventually (eventually_gt_atTop L.r)] with z hz
  have hn : z ∉ L.rim := hz.ne'
  rw [L.regular_eq hf hn, ind, ite_eq_right hz.not_gt, zero_smul, sub_zero, cauchy,
    ← mem_closedBall_zero_iff, ← isClosed_closedBall.closure_eq]
  refine circleAverage_mem_closure (convex_closedBall ..) L.pos.le
    ((L.kernel_cont hn).smul hf) ?_
  intro b hb
  rw [mem_closedBall_zero_iff, norm_smul, norm_div, ← dist_eq_norm, ← dist_eq_norm,
    mem_sphere.mp hb, div_mul_eq_mul_div]
  have den : dist z L.c + -L.r ≤ dist b z := by
    rw [dist_comm b]
    linarith [dist_triangle z b L.c, mem_sphere.mp hb]
  exact div_le_div₀ (mul_nonneg L.pos.le ((norm_nonneg _).trans (hM _ hb)))
    (mul_le_mul_of_nonneg_left (hM _ hb) L.pos.le) (sub_pos.mpr hz) den

end Loop

/-! ## Cauchy formula -/

variable {ι : Type*} [Fintype ι]

/-- Global Cauchy integral formula, for a cycle of circles. -/
public theorem formula [CompleteSpace E] {f : ℂ → E} (ho : IsOpen V)
    (hf : DifferentiableOn ℂ f V)
    (L : ι → Loop) (a : ι → ℂ) (sub : ∀ i, (L i).rim ⊆ V)
    (cycle : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0)
    {w : ℂ} (hw : ∀ i, w ∉ (L i).rim) :
    (∑ i, a i • (L i).cauchy f w) = (∑ i, a i * (L i).ind w) • f w := by
  have cont (i) := hf.continuousOn.mono (sub i)
  let G (z) := ∑ i, a i • (L i).regular f z
  have eq (z) (hz : ∀ i, z ∉ (L i).rim) :
      G z = (∑ i, a i • (L i).cauchy f z) - (∑ i, a i * (L i).ind z) • f z := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(L i).regular_eq (cont i) (hz i), smul_sub, smul_smul]
  have lim : Tendsto G (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun i _ => ((L i).tendsto_regular (cont i)).const_smul (a i))
  have diff : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ V
    · exact DifferentiableAt.fun_sum fun i _ =>
        ((L i).regular_diff ho hf (sub i) hz).const_smul _
    · have hn (i) : z ∉ (L i).rim := fun hb => hz (sub i hb)
      have d : DifferentiableAt ℂ (fun b => ∑ i, a i • (L i).cauchy f b) z :=
        DifferentiableAt.fun_sum fun i _ => ((L i).cauchy_diff (cont i) (hn i)).const_smul _
      refine d.congr_of_eventuallyEq ?_
      filter_upwards [eventually_all.mpr (fun i => (L i).ind_local (hn i))] with b hb
      rw [eq b (fun i => (hb i).1)]
      simp only [fun i => (hb i).2, cycle z hz, zero_smul, sub_zero]
  exact sub_eq_zero.mp ((eq w hw).symm.trans (diff.apply_eq_of_tendsto_cocompact w lim))

/-! ## Approximation -/

variable {κ : Type*} {g : κ → ℂ} {p : κ → Seminorm ℂ E} {d : κ → ℝ} {n : ℕ}

/-- Extendability test at contour points, paying the Cauchy kernel cost. -/
@[expose] public def TestContour (n : ℕ) (g : κ → ℂ) (p : κ → Seminorm ℂ E)
    (d : κ → ℝ) (f : ℂ → E) (L : Loop) : Prop :=
  ∀ b ∈ L.rim, ∃ Q, Poly n Q ∧ Q b = f b ∧
    ∀ y, L.r / dist b (g y) * p y (Q (g y)) ≤ d y

variable [FiniteDimensional ℂ E] {f : ℂ → E}

private lemma loop_approx (L : Loop) (hf : ContinuousOn f L.rim)
    (hp : ∀ y v, p y v = 0 → v = 0) (hg : ∀ y, g y ∉ L.rim)
    (extn : TestContour n g p d f L) :
    PolyApprox (n-1) g p d (fun y => L.cauchy f (g y)) := by
  have := FiniteDimensional.complete ℂ E
  change _ ∈ {q | PolyApprox (n-1) g p d q}
  rw [← (PolyApprox.isClosed _ g hp d).closure_eq]
  unfold Loop.cauchy
  refine average_closure (PolyApprox.convex ..) L.pos.le
    (fun y => (L.kernel_cont (hg y)).smul hf) ?_
  intro b hb
  obtain ⟨Q, hQ, hQb, hcost⟩ := extn b hb
  obtain ⟨P, hP, hdiv⟩ := hQ.divide b
  refine ⟨_, hP.const_smul (b - L.c), fun y => ?_⟩
  have ne : b - g y ≠ 0 := sub_ne_zero.mpr (L.ne (hg y) hb)
  have eq :
      ((b - L.c) / (b - g y)) • f b - (b - L.c) • P (g y) =
        ((b - L.c) / (b - g y)) • Q (g y) := by
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← smul_sub, ← hQb,
      ← neg_sub (Q (g y)) (Q b), ← hdiv, ← neg_smul, neg_sub, smul_smul, div_mul_cancel₀ _ ne]
  rw [eq, map_smul_eq_mul, norm_div, ← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hb]
  exact hcost y

/-- Cycle of signed (or phased) circles in an open set. -/
public structure Cycle (V : Set ℂ) (L : ι → Loop) (a : ι → ℂ) : Prop where
  op : IsOpen V
  sub : ∀ i, (L i).rim ⊆ V
  norm : ∀ i, ‖a i‖ = 1
  vanishing : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0

/-- A point enclosed once. -/
public structure Inside (L : ι → Loop) (a : ι → ℂ) (z : ℂ) : Prop where
  off : ∀ i, z ∉ (L i).rim
  ind : ∑ i, a i * (L i).ind z = 1

variable {L : ι → Loop} {a : ι → ℂ}

public theorem Cycle.approx (hc : Cycle V L a) (hf : DifferentiableOn ℂ f V)
    (hp : ∀ y v, p y v = 0 → v = 0) (hg : ∀ y, Inside L a (g y))
    (extn : ∀ i, TestContour n g p d f (L i)) :
    PolyApprox (n-1) g p (fun y => Fintype.card ι * d y) (fun y => f (g y)) := by
  have := FiniteDimensional.complete ℂ E
  have eq (y) : ∑ i, a i • (L i).cauchy f (g y) = f (g y) := by
    rw [formula hc.op hf L a hc.sub hc.vanishing (hg y).off, (hg y).ind, one_smul]
  have approx (i) := (loop_approx (L i) (hf.continuousOn.mono (hc.sub i)) hp
    (fun y => (hg y).off i) (extn i)).smul (a i)
  simpa [eq, hc.norm] using PolyApprox.sum Finset.univ (fun i _ => approx i)

variable {A : Finset ℂ} {J K : Set (U A)} {N : U A → Seminorm ℂ E} {x : U A}

/-- Construct a polynomial approximating f on K, with exact agreement
at x. The error estimate uses the individual costs of f on the contours. -/
public theorem Cycle.interpolate (hc : Cycle V L a) (hf : DifferentiableOn ℂ f V)
    {m : ℕ} (hm : 0 < m) {B e : ℝ} (he : 0 ≤ e)
    (extn : Extends J N n B)
    (sub : K ⊆ J) (hx : x ∈ K)
    (subJ : V ⊆ (fun z : U A => (z : ℂ)) '' J)
    (enclosed : ∀ y ∈ K, Inside L a y)
    (cost : ∀ i (b : U A), (b : ℂ) ∈ (L i).rim → ∀ y ∈ K,
      (L i).r / dist b y * ((dist y x / dist b x) ^ m * (B * N b (f b))) ≤ e) :
    ∃ P, Poly (m + n - 1) P ∧ P x = f x ∧
      ∀ y ∈ K, N y (f y - P y) ≤ Fintype.card ι * e := by
  classical
  let d (y : K) := if y.val = x then 0 else e
  let g (y : K) := (y.val : ℂ)
  have test (i) : TestContour (m + n) g (fun y => N y) d f (L i) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := subJ (hc.sub i hz)
    obtain ⟨Q,hQ,hQb,hQcost⟩ := extn.poly hb (f b)
    have pow : Poly m (fun z : ℂ => ((z - x) / ((b : ℂ) - x)) ^ m) :=
      (Poly.pow_id m).comp_linear
        ((Poly.id.sub (Poly.const _)).mul_const _)
    refine ⟨_, pow.smul hQ, ?_, ?_⟩
    · have ne := (L i).ne ((enclosed x hx).off i) hz
      rw [hQb, div_self (sub_ne_zero.mpr ne), one_pow, one_smul]
    · rintro ⟨y,hy⟩
      rw [map_smul_eq_mul, norm_pow, norm_div, ← dist_eq_norm, ← dist_eq_norm]
      dsimp only [d,g]
      split
      · subst y; simp [hm.ne']
      refine le_trans ?_ (cost i b hz y hy)
      simp only [Subtype.dist_eq]
      gcongr
      · exact div_nonneg (L i).pos.le dist_nonneg
      · exact hQcost y (sub hy)
  obtain ⟨P, hP, hcost⟩ := hc.approx (g := g) (p := fun y => N y) hf (fun y => extn.sep (sub y.prop))
    (fun y => enclosed y y.prop) test
  refine ⟨P,hP,?_,?_⟩
  · refine (sub_eq_zero.mp (extn.sep (sub hx) _ (le_antisymm ?_ (apply_nonneg ..)))).symm
    simpa [d,g] using hcost ⟨x,hx⟩
  · intro y hy
    exact (hcost ⟨y,hy⟩).trans
      (mul_le_mul_of_nonneg_left (by unfold d; split <;> simp [he]) (by positivity))

end OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle
