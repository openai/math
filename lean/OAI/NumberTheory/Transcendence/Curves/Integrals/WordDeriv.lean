module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Words
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsTopology
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Holonomy
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Differential equations for word series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Series

open Topology Filter

variable {α β : Type*} {b c : Bound}

theorem tendsto_iff {R T : Type*} [Zero R] [TopologicalSpace R]
    {f : T → Series R α b} {g : Series R α b} {p : Filter T} :
    Tendsto f p (𝓝 g) ↔ ∀ l, Tendsto (fun t => f t l) p (𝓝 (g l)) := by
  refine ⟨fun h l => ((continuous_get l).tendsto g).comp h, fun h => ?_⟩
  rw [coeffHomeomorph.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro w
  change Tendsto (fun t => (f t).coeff w) _ (𝓝 (g.coeff w))
  simpa only [coeff_eq] using h (w : List α)

section

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]

def HasCoeffDerivAt (f : K → Series ℂ α b) (f' : Series ℂ α b) (x : K) : Prop :=
  ∀ l, HasDerivAt (fun t => f t l) (f' l) x

variable {f g : K → Series ℂ α b} {f' g' : Series ℂ α b} {x : K}
namespace HasCoeffDerivAt

protected theorem mk (h : ∀ l : List α, b.Allows l.length →
    HasDerivAt (fun t => f t l) (f' l) x) :
    HasCoeffDerivAt f f' x := by
  intro l
  by_cases hl : b.Allows l.length
  · exact h _ hl
  · simp only [apply_long _ hl]
    exact hasDerivAt_const ..

theorem continuousAt (h : HasCoeffDerivAt f f' x) : ContinuousAt f x :=
  tendsto_iff.mpr (fun l => (h l).continuousAt)

theorem unique (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt f g' x) :
    f' = g' := ext fun l _ => (h l).unique (k l)

theorem congr (h : HasCoeffDerivAt f f' x) (he : g =ᶠ[𝓝 x] f) :
    HasCoeffDerivAt g f' x :=
  fun l => (h l).congr_of_eventuallyEq (he.fun_comp (fun q => q l))

theorem const (q : Series ℂ α b) (x : K) :
    HasCoeffDerivAt (fun _ => q) 0 x :=
  fun _ => by rw [zero_apply]; exact hasDerivAt_const ..

theorem add (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt g g' x) :
    HasCoeffDerivAt (fun t => f t + g t) (f' + g') x := by
  intro l
  simp only [add_apply]
  exact (h l).add (k l)

theorem mul (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt g g' x) :
    HasCoeffDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  refine .mk fun l hl => ?_
  simp only [add_apply, mul_apply _ _ hl, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun p _ => (h p.1).mul (k p.2))

theorem mul_const (h : HasCoeffDerivAt f f' x) (q : Series ℂ α b) :
    HasCoeffDerivAt (fun t => f t * q) (f' * q) x := by
  simpa using h.mul (.const q x)

theorem smul_const {a : K → ℂ} {a' : ℂ} (q : Series ℂ α b)
    (ha : HasDerivAt a a' x) :
    HasCoeffDerivAt (fun t => a t • q) (a' • q) x := by
  intro l
  simp only [smul_apply]
  exact ha.mul_const _

theorem comp {a : K → ℂ} {a' : ℂ} {F : ℂ → Series ℂ α b}
    (h : HasCoeffDerivAt F f' (a x)) (ha : HasDerivAt a a' x) :
    HasCoeffDerivAt (fun t => F (a t)) (a' • f') x := by
  intro l
  rw [smul_apply]
  exact (h l).scomp x ha

theorem relabel (i : β → α) (h : HasCoeffDerivAt f f' x) :
    HasCoeffDerivAt (fun t => Series.relabel i (f t)) (Series.relabel i f') x := by
  intro l
  simp only [relabel_apply]
  exact h _

end HasCoeffDerivAt

end

private theorem exp_deriv_zero {q : Series ℂ α b} (hq : aug q = 0) :
    HasCoeffDerivAt (fun t : ℂ => exp (t • q)) q 0 := by
  intro l
  simp only [exp, univariate_apply, map_smul, pos_of_aug_zero hq, smul_pow,
    sum_apply, smul_apply, smul_eq_mul]
  suffices H : q l = ∑ i ∈ Finset.range (l.length+1),
      algebraMap ℚ ℂ (i.factorial : ℚ)⁻¹ * ((i * (0 : ℂ) ^ (i-1)) * (q ^ i) l) by
    exact H.symm ▸ HasDerivAt.fun_sum
      (fun i _ => ((hasDerivAt_pow i (0 : ℂ)).mul_const _).const_mul _)
  cases l with
  | nil => simp [← aug_apply, hq]
  | cons a l =>
    rw [Finset.sum_eq_single_of_mem 1 (by simp)]
    · simp
    · intro i _ hi
      by_cases h : i = 0
      · simp [h]
      · simp [zero_pow (show i-1 ≠ 0 by omega)]

theorem exp_add_smul (q : Series ℂ α b) (s t : ℂ) :
    exp ((s + t) • q) = exp (s • q) * exp (t • q) := by
  rw [add_smul]
  exact exp_add (((Commute.refl q).smul_left _).smul_right _)

theorem exp_deriv {q : Series ℂ α b} (hq : aug q = 0) (z : ℂ) :
    HasCoeffDerivAt (fun t => exp (t • q)) (q * exp (z • q)) z := by
  have h : HasCoeffDerivAt (fun t => exp (t • q)) q ((fun t => t - z) z) := by
    simpa using exp_deriv_zero hq
  simpa only [one_smul, ← exp_add_smul, sub_add_cancel] using
    (h.comp (a := fun t => t-z) ((hasDerivAt_id' z).sub_const z)).mul_const (exp (z • q))

section

variable {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
  {f g : K → Series ℂ α b} {s : Set K} {x : K}

theorem coeff_unique
    (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s) (he : f x = g x)
    (h : ∀ l : List α, b.Allows l.length →
      (∀ z ∈ s, ∀ w : List α, w.length < l.length → f z w = g z w) →
      ∀ z ∈ s, ∃ d, HasDerivAt (fun t => f t l) d z ∧ HasDerivAt (fun t => g t l) d z) :
    s.EqOn f g := by
  suffices ∀ l : List α, b.Allows l.length → ∀ z ∈ s, f z l = g z l from
    fun _ hz => ext fun _ hl => this _ hl _ hz
  intro l
  induction l using WellFounded.induction (measure (fun l : List α => l.length)).wf with
  | h l ih =>
    intro hl
    specialize h l hl (fun z hz w hw => ih w hw (hl.mono hw.le) z hz)
    choose d hf hg using h
    exact fun _ hz => hs.eqOn_of_deriv_eq hc
      (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hf z hz).deriv.trans (hg z hz).deriv.symm) hx (by rw [he]) hz

end

section

variable {R : Type*} [CommSemiring R] {a u v : Series R α b} {l : List α}

theorem left_mul_congr_short (ha : aug a = 0) (hl : b.Allows l.length)
    (he : ∀ w : List α, w.length < l.length → u w = v w) :
    (a * u) l = (a * v) l := by
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ h
  simp only [mem_splits] at h
  subst l
  cases p with
  | nil => simp [← aug_apply, ha]
  | cons => dsimp; rw [he _ (by simp)]

theorem right_mul_congr_short (ha : aug a = 0) (hl : b.Allows l.length)
    (he : ∀ w : List α, w.length < l.length → u w = v w) :
    (u * a) l = (v * a) l := by
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ h
  simp only [mem_splits] at h
  subst l
  cases q with
  | nil => simp [← aug_apply, ha]
  | cons => dsimp; rw [he _ (by simp)]

end

theorem ode_unique {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
    {f g : K → Series ℂ α b} {s : Set K} {x : K}
    (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s) (he : f x = g x)
    (a : K → Series ℂ α b) (ha : ∀ z ∈ s, aug (a z) = 0)
    (hf : ∀ z ∈ s, HasCoeffDerivAt f (a z * f z) z)
    (hg : ∀ z ∈ s, HasCoeffDerivAt g (a z * g z) z) :
    s.EqOn f g := by
  refine coeff_unique hs hc hx he fun l hl h z hz => ⟨_, hf z hz l, ?_⟩
  rw [left_mul_congr_short (ha z hz) hl (h z hz)]
  exact hg z hz l

end Series

open Series Analytic

section

variable {C α : Type*} [TopologicalSpace C] [Plots C] [IsAnalyticCurve C]
  {b : Bound} {s : Set ℂ}

-- A horizontal section on s gives a formula for holonomy along paths in s.

variable {p : ℂ → C} (hp : ∀ z ∈ s, HolAt p z)

def plotMap : C(s, C) :=
  ⟨fun z => p z, continuous_iff_continuousAt.mpr fun z =>
    (hp _ z.prop).continuousAt.comp continuous_subtype_val.continuousAt⟩

theorem horizontal_transport (hs : IsOpen s)
    (ω : α → OneForm C) (F : ℂ → Series ℂ α b)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F (letters (fun i => (ω i).eval p z) * F z) z)
    {x y : s} (γ : πpath x y) :
    F y = holonomy b ω (γ.map (plotMap hp)) * F x := by
  have : IsAnalyticCurve s := .of_isOpen hs
  have hplot : ∀ z, HolAt (plotMap hp) z :=
    fun z => (hp _ z.prop).comp regAt_subtype_val
  rw [holonomy_map _ _ _ _ hplot]
  refine holonomy_unique (x := x) _ (fun z _ => F z) ?_ ?_ γ
  · exact fun {z} _ => (he _ z.prop).trans (he _ x.prop).symm
  intro z _ a l hl
  refine ⟨fun w => F w (a::l), ⟨_, Filter.univ_mem, fun _ _ _ => rfl⟩, ?_⟩
  rintro q t rfl hq
  let f (t : ℂ) : ℂ := q t
  have hf : AnalyticAt ℂ f t := (regAt_subtype_val.comp hq).analyticAt
  dsimp only
  rw [OneForm.pull_eval _ _ _ hq]
  change HasDerivAt _ ((ω a).eval (p ∘ f) _ * F (f t) l) _
  have h' := h _ (q t).prop (a::l)
  rw [letters_mul _ _ _ _ hl] at h'

  rw [OneForm.comp _ (hp _ (q t).prop) hf, mul_right_comm]
  exact h'.comp t hf.differentiableAt.hasDerivAt

include hp in
theorem exists_horizontal_transport (hs : IsOpen s) (hc : IsPathConnected s)
    (ω : α → OneForm C) (F : ℂ → Series ℂ α b)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F (letters (fun i => (ω i).eval p z) * F z) z)
    (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ γ : πpath (p x) (p y), F y = holonomy b ω γ * F x := by
  have : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hc
  exact ⟨_, horizontal_transport hp hs ω F he h
    (.mk (PathConnectedSpace.somePath ⟨x, hx⟩ ⟨y, hy⟩))⟩

end

end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves
namespace Series

open Analytic Topology Filter Set

private theorem primitive {s : Set ℂ} (hs : IsOpen s) [SimplyConnectedSpace s]
    {x : ℂ} (hx : x ∈ s) (y : ℂ) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g s) :
    ∃ f : ℂ → ℂ, f x = y ∧ ∀ z ∈ s, HasDerivAt f (g z) z := by
  have := IsAnalyticCurve.of_isOpen hs
  have h : ∀ z : s, HolAt (fun w : s => g w) z :=
    fun z => (holAt_iff.mpr (hg z z.prop)).comp regAt_subtype_val
  let ω := OneForm.mul _ h (OneForm.d Subtype.val (fun _ => regAt_subtype_val))
  obtain ⟨f, hf, he⟩ := exists_primitive (⟨x, hx⟩ : s) ω (by
    intro γ; rw [Subsingleton.elim γ (.refl _)]; simp)
  classical
  let p (z : ℂ) : s := if h : z ∈ s then ⟨z, h⟩ else ⟨x, hx⟩
  refine ⟨fun z => f (p z) - f (p x) + y, by simp, fun z hz => ?_⟩
  have pe : Subtype.val ∘ p =ᶠ[𝓝 z] id := (hs.eventually_mem hz).mono (by
    intro t ht; simp [p, ht])

  have hp : HolAt p z := regAt_subtype.mpr (holAt_iff.mpr (analyticAt_id.congr pe.symm))
  have e : deriv (f ∘ p) z = g z := by
    rw [← OneForm.d_eval f hf hp, he]
    unfold ω
    rw [OneForm.mul_eval, OneForm.d_eval _ _ hp, pe.deriv_eq]
    simp [p, hz]
  rw [← e]
  exact ((((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt).sub_const _).add_const _

theorem analytic_ext_except {s : Set ℂ} {x : ℂ} {f g : ℂ → ℂ}
    (hs : IsOpen s) (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (h : ∀ z ∈ s, z ≠ x → f z = g z) :
    ∀ z ∈ s, f z = g z := by
  intro z hz
  obtain rfl | hx := eq_or_ne z x
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (show f =ᶠ[𝓝[≠] z] g by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz),
          self_mem_nhdsWithin] with w hw hne using h w hw hne)
  · exact h z hz hx

variable {α : Type*}

/-- Solve triangular constraints by recursion. `step i f` chooses `y`
which solves the constraint at step `i` given any sequence coinciding with
`f` in earlier steps. -/
theorem solve_triangular {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {M : ι → Type*} (init : ∀ i, M i)
    (P : (i : ι) → (∀ j, M j) → M i → Prop)
    (step : ∀ i (f : ∀ j, M j), ∃ y, ∀ g : ∀ j, M j, (∀ j, r j i → g j = f j) → P i g y) :
    ∃ f : ∀ i, M i, ∀ i, P i f (f i) := by
  classical
  choose ψ h using step
  let step' i (F : ∀ j, r j i → M j) := ψ i (fun j => if h : r j i then F j h else init j)
  refine ⟨hr.fix step', fun i => ?_⟩
  rw [hr.fix_eq step' i]
  exact h _ _ _ (fun _ hj => by rw [dite_eq_left hj])

structure IsLogGauge (s : Set ℂ) (x : ℂ) (A G : ℂ → Words ℂ α) : Prop where
  analytic (l) : AnalyticOnNhd ℂ (fun z => G z l) s
  center : G x = 1
  eqn (z : ℂ) (hz : z ∈ s) (hne : z ≠ x) :
    HasCoeffDerivAt G ((z-x)⁻¹ • (A z * G z - G z * A x)) z

theorem analytic_mul {s : Set ℂ} {f g : ℂ → Words ℂ α}
    (hf : ∀ l, AnalyticOnNhd ℂ (fun z => f z l) s)
    (hg : ∀ l, AnalyticOnNhd ℂ (fun z => g z l) s)
    (l : List α) : AnalyticOnNhd ℂ (fun z => (f z * g z) l) s := by
  simp_rw [mul_apply _ _ (show Bound.top.Allows l.length by simp)]
  exact Finset.analyticOnNhd_fun_sum _ (fun _ _ => (hf _).mul (hg _))

variable {s : Set ℂ} {x : ℂ} {A G H : ℂ → Words ℂ α}

private theorem rhs_congr {F H A R : Words ℂ α} (ha : aug A = 0) (hr : aug R = 0)
    (d : ℂ) (l : List α) (he : ∀ w : List α, w.length < l.length → F w = H w) :
    (d • (A * F - F * R)) l = (d • (A * H - H * R)) l := by
  simp only [smul_apply, sub_apply]
  rw [left_mul_congr_short ha (by simp) he, right_mul_congr_short hr (by simp) he]

theorem IsLogGauge.unique (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : ∀ z ∈ s, aug (A z) = 0)
    (hG : IsLogGauge s x A G) (hH : IsLogGauge s x A H) : EqOn G H s := by
  refine coeff_unique hs hc hx (hG.center.trans hH.center.symm) ?_
  intro l _ hh z hz
  refine ⟨_, ((hG.analytic l) z hz).differentiableAt.hasDerivAt, ?_⟩
  have e := analytic_ext_except (x := x) hs (hG.analytic l).deriv (hH.analytic l).deriv
    (fun w hw hn => by
      rw [(hG.eqn w hw hn l).deriv, (hH.eqn w hw hn l).deriv]
      exact rhs_congr (ha w hw) (ha x hx) _ _ (hh w hw)) z hz
  rw [e]
  exact (hH.analytic l z hz).differentiableAt.hasDerivAt

theorem IsLogGauge.aug (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : ∀ z ∈ s, Series.aug (A z) = 0)
    (hG : IsLogGauge s x A G) (z : ℂ) (hz : z ∈ s) :
    Series.aug (G z) = 1 := by
  have h : ∀ w ∈ s, deriv (fun u => G u []) w = 0 :=
    analytic_ext_except (x := x) hs (hG.analytic []).deriv analyticOnNhd_const
      (fun w hw hn => by rw [(hG.eqn w hw hn []).deriv]; simp [← aug_apply, ha w hw, ha x hx])
  simpa [hG.center, aug_apply] using hs.is_const_of_deriv_eq_zero hc
    (hG.analytic []).differentiableOn (fun _ => h _) hz hx

theorem exists_log_gauge (hs : IsOpen s) [SimplyConnectedSpace s] (hx : x ∈ s)
    (ha : ∀ z ∈ s, aug (A z) = 0)
    (hA : ∀ l, AnalyticOnNhd ℂ (fun z => A z l) s) :
    ∃ G, IsLogGauge s x A G := by
  let c (l : List α) := (1 : Words ℂ α) l
  let M l := { f : ℂ → ℂ // AnalyticOnNhd ℂ f s ∧ f x = c l }
  let G (f : ∀ l, M l) (z) : Words ℂ α := of (fun l => (f l).val z)
  have val f z l : G f z l = (f l).val z := of_apply _ (by simp)
  have center f : G f x = 1 := ext fun _ _ => (val ..).trans (f _).prop.2
  have an f l : AnalyticOnNhd ℂ (fun z => G f z l) s := by
    simp_rw [val]
    exact (f l).prop.1
  let P l (f : ∀ l, M l) (y : M l) : Prop :=
    ∀ z ∈ s, z ≠ x → HasDerivAt y.val
      (((z-x)⁻¹ • (A z * G f z - G f z * A x)) l) z
  suffices ∃ f, ∀ l, P l f (f l) by
    obtain ⟨f, hf⟩ := this
    refine ⟨G f, an f, center f, fun z hz hn l => ?_⟩
    simp_rw [val]
    exact hf l z hz hn
  refine solve_triangular (M := M) (measure List.length).wf
    (fun l => ⟨fun _ => c l, analyticOnNhd_const, rfl⟩) P ?_
  intro l f
  let N z := (A z * G f z - G f z * A x) l
  have anN : AnalyticOnNhd ℂ N s := by
    unfold N
    simp_rw [sub_apply]
    exact (analytic_mul hA (an f) l).sub
      (analytic_mul (an f) (g := fun _ => A x) (fun _ => analyticOnNhd_const) l)
  have N0 : N x = 0 := by simp [N, center]
  have anD : AnalyticOnNhd ℂ (dslope N x) s :=
    ((Complex.differentiableOn_dslope (hs.mem_nhds hx)).mpr anN.differentiableOn).analyticOnNhd hs
  obtain ⟨y, hy, dy⟩ := primitive hs hx (c l) anD
  have any : AnalyticOnNhd ℂ y s :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (dy z hz).differentiableAt.differentiableWithinAt) hs
  refine ⟨⟨y, any, hy⟩, fun g hg z hz hn => ?_⟩
  have he w (hw : w.length < l.length) : G g z w = G f z w := by
    rw [val, val, hg w hw]
  rw [rhs_congr (ha z hz) (ha x hx) _ _ he, smul_apply, smul_eq_mul]
  specialize dy z hz
  rw [dslope_of_ne _ hn, slope_def_field, N0, sub_zero, div_eq_inv_mul] at dy
  exact dy

section

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ] {b : Bound}

/-- Undo a logarithmic gauge transformation. -/
theorem HasCoeffDerivAt.frame {z : K} {G : K → Series ℂ α b} {w : K → ℂ} {d : ℂ}
    {Q R : Series ℂ α b} (hR : aug R = 0)
    (hw : HasDerivAt w d z)
    (h : HasCoeffDerivAt G (Q * G z - d • (G z * R)) z) :
    HasCoeffDerivAt (fun t => G t * exp (w t • R))
      (Q * (G z * exp (w z • R))) z := by
  simpa only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, sub_add_cancel]
    using h.mul ((exp_deriv hR (w z)).comp (a := w) hw)

end

end Series
end OAI.NumberTheory.Transcendence.Curves
