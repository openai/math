module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphColumns
public import OAI.Analysis.TaylorTruncation
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Uniform local coefficient bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Real (exp log)
open MatrixApprox
open OAI.Analysis

-- Generic compactness maneuver (as Mathlib
-- IsCompact.eventually_forall_of_forall_eventually).
lemma evGlobal {X Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {l : Filter X} {P : X → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝 y, P z.1 z.2) : ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  have h' : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z.1 z.2 := hK.mem_prod_nhdsSet_of_forall h
  filter_upwards [h'.curry] with x hx y hy using hx.self_of_nhdsSet y hy

open Line

variable [IsSurface S] {L : Line S} {x : S} {F G : Scope S}

structure Glass (L : Line S) (F : Scope S) (x : S) : Prop where
  focus : Coord F.height x
  frame : L.Frame F.frame x

lemma Glass.eventually (h : Glass L F x) : ∀ᶠ y in 𝓝 x, Glass L F y :=
  (h.focus.eventually.and h.frame.eventually).mono fun _ hy => ⟨hy.1,hy.2⟩

lemma taylorCoefficient_cost {w : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} {d : ℝ}
    (hf : ∀ z ∈ closedBall w r, AnalyticAt ℂ f z ∧ ‖f z‖ ≤ exp d)
    (k : ℕ) : ‖taylorCoefficient w k f‖ ≤ exp (d + -log r * k) := by
  rw [Real.exp_add, mul_comm (-log r), Real.exp_nat_mul, Real.exp_neg, Real.exp_log hr, inv_pow, ← div_eq_mul_inv]
  exact norm_taylorCoefficient_le hr (fun _ hz => (hf _ hz).1)
    (fun _ hz => (hf _ (sphere_subset_closedBall hz)).2) _

/-- Cost to estimate any local coefficient from values. -/
lemma Glass.cauchy (h : Glass L F x) {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ c > 0, ∀ᶠ y in 𝓝 x, ∀ d : ℝ, ∀ f,
      (∀ z ∈ U, L.Regular f z ∧ ‖f z / F.frame z‖ ≤ exp d) →
      ∀ k : ℕ, ‖F.C y k f‖ ≤ exp (d + c * k) := by
  let t := zoom F.height x
  let w := delta F.height x
  have a : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ t.source ∧ t z ∈ U ∧ L.Frame F.frame (t z) :=
    (t.open_source.eventually_mem h.focus.source).and
      (h.focus.across.eventually ((eventually_mem_set.mpr hU).and h.frame.eventually))
  obtain ⟨r,hr,ha⟩ := (Metric.nhds_basis_closedBall.mem_iff.mp a)
  have hp := half_pos hr
  refine ⟨max 1 (-log (r/2)), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  filter_upwards [h.eventually, hU, h.focus.toward.eventually (closedBall_mem_nhds _ hp),
    h.focus.right.eventually_nhds] with y hy hyU hyw hy' d f hf k
  let g := (f / F.frame) ∘ t
  have eq : F.C y k f = taylorCoefficient (w y) k g := by
    apply (hf y hyU).1.cf_read hy.focus hy.frame
    filter_upwards [hy'] with z hz
    rw [show w y + delta F.height y z = w z by unfold w delta; abel]
    simp only [g, Function.comp_apply, show t (w z) = z from hz, Pi.div_apply]
  rw [eq]
  refine (taylorCoefficient_cost hp ?_ k).trans (Real.exp_le_exp.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))))
  intro z hz
  change dist (w y) 0 ≤ r/2 at hyw
  obtain ⟨hz',hu,he⟩ := ha ((closedBall_subset_closedBall' (by linarith)) hz)
  exact ⟨(he.read t hz').mp (hf _ hu).1,(hf _ hu).2⟩

lemma evExp {X : Type*} [TopologicalSpace X] {x : X} {f : X → ℝ}
    (hf : ContinuousAt f x) : ∃ a > 0, ∀ᶠ y in 𝓝 x, f y ≤ exp a := by
  obtain ⟨a,ha,hx⟩ := (eventually_gt_atTop (0:ℝ) |>.and (eventually_ge_atTop (f x))).exists
  exact ⟨a,ha,hf (Iic_mem_nhds (by linarith [Real.add_one_le_exp a] : f x < exp a))⟩

/-- Monomial in scope and frame. -/
abbrev Scope.beam (F : Scope S) (x : S) (k : ℤ) :=
  mono F.height x F.frame k

/-- Scope transition, G-observed from F-observed. -/
def lens (G F : Scope S) (x : S) (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  .of fun i j => G.C x i.val (F.beam x j.val)

lemma Glass.lens (h : Glass L F x) (g : Glass L G x) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, ∀ p : ℕ, MatSmall (C*p) (lens G F y p) := by
  obtain ⟨a,ha,he⟩ := evExp (h.frame.1.ratio g.frame).continuousAt.norm
  have hf := h.focus.1.continuousAt (closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨c,hc,b⟩ := g.cauchy (h.eventually.and (he.and hf))
  refine ⟨a+c,add_pos ha hc, ?_⟩
  filter_upwards [hf,b] with y hy by' p i j
  have pi : (i.val : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
  refine (by' a (F.beam y j.val) ?_ i.val).trans (Real.exp_le_exp.mpr ?_)
  swap
  · nlinarith only [ha,hc,pi,Nat.cast_nonneg (α := ℝ) i.val]
  rintro z ⟨hL,he',hz⟩
  rw [Scope.beam,mono,zpow_natCast]
  refine ⟨hL.frame.1.mul ((hL.focus.1.sub hol_const).pow _), ?_⟩
  rw [Pi.mul_apply,mul_div_assoc,norm_mul,Pi.pow_apply,norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)).trans he'
  rw [delta, ← dist_eq_norm]
  exact (dist_triangle_right _ _ (F.height x)).trans
    ((add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy)).trans (by norm_num))

lemma compact_lens {K : Set S} (hK : IsCompact K)
    (h : ∀ x ∈ K, Glass L F x) (g : ∀ x ∈ K, Glass L G x) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ K, ∀ p : ℕ, MatSmall (C*p) (lens G F x p) := by
  apply evGlobal hK
  intro x hx
  obtain ⟨a,_,ha⟩ := (h x hx).lens (g x hx)
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop a), tendsto_snd.eventually ha]
    with z hz hb p using (hb p).mono (by gcongr)

variable {j k : ℤ} {s : S → ℂ}

/-- Truncate, with arbitrary index set covering a range. -/
lemma Glass.truncate {ι : Type*} (h : Glass L F x) (hs : L.Low s x j)
    {d : Finset ι} {m : ι → ℤ} (inj : InjOn m d)
    (surj : SurjOn m d (Ico j k)) :
    L.Low (s - ∑ i ∈ d, F.C x (m i) s • F.beam x (m i)) x k := by
  refine ((hs.mero.sub (mero_sum (fun _ _ =>
    (step_mono h.focus h.frame _).mero.smul _))).low_iff h.focus h.frame).mpr ?_
  intro l hl
  rw [map_sub,sub_eq_zero,map_sum]
  simp_rw [map_smul, cf_mono h.focus h.frame, smul_eq_mul, mul_ite, mul_zero, mul_one]
  by_cases ht : l ∈ m '' d
  · obtain ⟨i,hi,rfl⟩ := ht
    rw [Finset.sum_eq_single_of_mem i hi
      (fun _ hu hn => ite_eq_right fun he => hn (inj hu hi he.symm)), ite_eq_left rfl]
  rw [Finset.sum_eq_zero (fun i hi => ite_eq_right fun he => ht ⟨i,hi,he.symm⟩)]
  exact hs.zero h.focus h.frame (lt_of_not_ge fun h => ht (surj ⟨h,hl⟩))

def Scope.head (F : Scope S) (x : S) (p : ℕ) (s : S → ℂ) :=
  ∑ i : Fin p, F.C x i.val s • F.beam x i.val

lemma Glass.head_low (h : Glass L F x) (hs : L.Safe s x) (p : ℕ) :
    L.Low (s - F.head x p s) x p := by
  refine h.truncate hs (m := fun i : Fin p => (i.val : ℤ)) (fun _ _ _ _ he => Fin.ext (Int.ofNat_inj.mp he)) ?_
  rintro l ⟨hl,hu⟩
  exact ⟨⟨l.toNat,by omega⟩,Finset.mem_univ _,by simp [hl]⟩

lemma Glass.refract (h : Glass L F x) (g : Glass L G x)
    (hs : L.Safe s x) {p : ℕ} (i : Fin p) :
    G.C x i.val s = ∑ j : Fin p, MeromorphicJets.lens G F x p i j * F.C x j.val s := by
  have ht := (h.head_low hs p).zero g.focus g.frame (i := i.val) (by omega)
  rw [map_sub,sub_eq_zero,Scope.head,map_sum] at ht
  rw [ht]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
