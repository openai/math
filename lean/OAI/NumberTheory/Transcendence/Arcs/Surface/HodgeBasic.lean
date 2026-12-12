module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.Riemann
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Perturb
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Measure.OpenPos


@[expose] public section
noncomputable section

open Topology Filter Set MeasureTheory

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open Analytic
open scoped ComplexConjugate
open Complex (I)

namespace Raw

variable {B : Profile} (α : Raw B)

/-- Use locally as instance. -/
@[implicit_reducible] def plots : Plots B.X :=
  Plots.ofAtlas (T := fun _ => ℂ) (fun e : α.riemann.charts => e.val)

variable {e : OpenPartialHomeomorph B.X ℂ} {x : B.X}

def asChart (he : e ∈ α.riemann.charts) : letI := α.plots; Chart B.X ℂ :=
  Plots.chartOfAtlas (k := .hol) (T := fun _ => ℂ)
    (fun e : α.riemann.charts => e.val)
    (by
      intro i j z hz
      have h := α.riemann.transition i.prop j.prop (i.val.map_target hz.1) hz.2
      rw [i.val.right_inv hz.1] at h
      exact holAt_of_analyticAt h)
    ⟨e, he⟩

lemma pureDim : letI := α.plots; PureDim B.X 1 := by
  let := α.plots
  intro y
  obtain ⟨d, hd, hy⟩ := α.riemann.cover y
  exact ((α.asChart hd).hasDim_iff hy).mp (pureDim_complex _)

lemma regAt_chart (he : e ∈ α.riemann.charts) (hx : x ∈ e.source) :
    letI := α.plots; HolAt e x := by
  let := α.plots
  exact (α.asChart he).regAt hx

lemma regAt_symm (he : e ∈ α.riemann.charts) {z} (hz : z ∈ e.target) :
    letI := α.plots; HolAt e.symm z := by
  let := α.plots
  exact (α.asChart he).symm_regAt hz

end Raw

/-! ## Primitives and regularity -/

variable {B : Profile}
  {c d : Cocycle B.X ℂ} {f g : B.X → ℂ} {x : B.X}

def Local (c : Cocycle B.X ℂ) (f : B.X → ℂ) (x : B.X) : Prop :=
  ∃ U ∈ 𝓝 x, Primitive c U f

lemma Raw.local_exists (α : Raw B) (c : Cocycle B.X ℂ) (x) : ∃ f, Local c f x := by
  obtain ⟨e, he, -, r, hr, ht⟩ := α.centered_disk x univ_mem
  obtain ⟨f,h⟩ := c.primitive_of_simply (source_simply e hr ht)
  exact ⟨f, _, he.nhds, h⟩

namespace Local

lemma eventually (hf : Local c f x) : ∀ᶠ y in 𝓝 x, Local c f y := by
  obtain ⟨U, hu, h⟩ := hf
  exact (eventually_eventually_nhds.mpr (eventually_mem_set.mpr hu)).mono
    fun _ hy => ⟨U, hy, h⟩

lemma const_add (hf : Local c f x) (hg : Local c g x) :
    ∃ a, g =ᶠ[𝓝 x] (fun y => f y + a) := by
  obtain ⟨U, hu, hf⟩ := hf
  obtain ⟨V, hv, hg⟩ := hg
  exact ⟨g x - f x, hg.eventually_eq (hf.add_const _) hv hu (by simp)⟩

lemma zero : Local (0 : Cocycle B.X ℂ) (fun _ => 0) x :=
  ⟨_, univ_mem, .zero⟩

lemma cob (f : B.X → ℂ) (x) : Local (.cob f) f x :=
  ⟨_, univ_mem, .cob _ _⟩

lemma add (hf : Local c f x) (hg : Local d g x) :
    Local (c+d) (fun y => f y + g y) x := by
  obtain ⟨U, hu, hf⟩ := hf
  obtain ⟨V, hv, hg⟩ := hg
  exact ⟨_, inter_mem hu hv, (hf.mono inter_subset_left).add (hg.mono inter_subset_right)⟩

lemma sub (hf : Local c f x) (hg : Local d g x) :
    Local (c-d) (fun y => f y - g y) x := by
  obtain ⟨U, hu, hf⟩ := hf
  obtain ⟨V, hv, hg⟩ := hg
  exact ⟨_, inter_mem hu hv, (hf.mono inter_subset_left).sub (hg.mono inter_subset_right)⟩

lemma map {F : Type*} [FunLike F ℂ ℂ] [AddMonoidHomClass F ℂ ℂ]
    (hf : Local c f x) (φ : F) : Local (c.map φ) (fun y => φ (f y)) x := by
  obtain ⟨U, hu, hf⟩ := hf
  exact ⟨_, hu, hf.map _⟩

lemma smul (hf : Local c f x) (a : ℂ) : Local (a • c) (fun y => a * f y) x := by
  obtain ⟨U, hu, hf⟩ := hf
  exact ⟨_, hu, hf.smul _⟩

end Local

namespace Cocycle

variable {X : Type*} [TopologicalSpace X]

instance : Star (Cocycle X ℂ) := ⟨fun c => c.map conj⟩

@[simp] lemma star_ev (c : Cocycle X ℂ) {x y} (p : Curves.πpath x y) :
    (star c).ev p = conj (c.ev p) := rfl

instance : StarAddMonoid (Cocycle X ℂ) where
  star_involutive _ := by ext; simp
  star_add _ _ := by ext; simp

instance : StarModule ℂ (Cocycle X ℂ) where
  star_smul _ _ := by ext; simp

end Cocycle

lemma Local.star (hf : Local c f x) : Local (star c) (fun y => conj (f y)) x :=
  hf.map _

lemma Dormant.star (h : Dormant c) : Dormant (star c) := h.map conj

lemma Dormant.local_zero (h : Dormant c) (hx : x ∈ B.marks) :
    Local c (fun _ => 0) x := h _ hx

namespace Raw

variable (α : Raw B)

def RegularAt (k : Reg) (c : Cocycle B.X ℂ) (x : B.X) : Prop :=
  letI := α.plots
  ∀ ⦃f⦄, Local c f x → RegAt k f x

structure Nice (c : Cocycle B.X ℂ) : Prop where
  cont ⦃x : B.X⦄ ⦃f : B.X → ℂ⦄ : Local c f x → ContinuousAt f x
  off ⦃x : B.X⦄ : x ∉ B.marks → α.RegularAt .smooth c x

def Regular (k : Reg) (c : Cocycle B.X ℂ) : Prop :=
  ∀ x, α.RegularAt k c x

variable {α} {k : Reg}

lemma regularAt_iff (hf : Local c f x) :
    α.RegularAt k c x ↔ (letI := α.plots; RegAt k f x) := by
  refine ⟨fun h => h hf, fun h g hg => ?_⟩
  let := α.plots
  obtain ⟨a,ha⟩ := hf.const_add hg
  exact (RegAt.add h regAt_const).congr ha.symm

lemma RegularAt.reg (h : α.RegularAt k c x) (hf : Local c f x) :
    letI := α.plots; RegAt k f x := h hf

lemma RegularAt.smooth (h : α.RegularAt k c x) : α.RegularAt .smooth c x :=
  letI := α.plots
  fun _ hf => (h.reg hf).smoothAt

lemma Regular.smooth (h : α.Regular k c) : α.Regular .smooth c :=
  fun x => (h x).smooth

lemma Regular.nice (h : α.Regular k c) : α.Nice c :=
  letI := α.plots
  ⟨fun x _ hf => ((h x).reg hf).continuousAt, fun x _ => h.smooth x⟩

lemma regularAt_zero : α.RegularAt k 0 x := by
  let := α.plots
  exact (regularAt_iff Local.zero).mpr regAt_const

lemma regular_zero : α.Regular k 0 := fun _ => regularAt_zero

lemma nice_zero : α.Nice 0 := (regular_zero (k := .hol)).nice

lemma regularAt_of_dormant (h : Dormant c) (hx : x ∈ B.marks) : α.RegularAt k c x := by
  let := α.plots
  exact (regularAt_iff (h.local_zero hx)).mpr regAt_const

lemma Nice.regular (hc : α.Nice c) (h : Dormant c) : α.Regular .smooth c := by
  intro x
  by_cases hx : x ∈ B.marks
  · exact regularAt_of_dormant h hx
  · exact hc.off hx

lemma regularAt_cob_iff :
    α.RegularAt k (.cob f) x ↔ (letI := α.plots; RegAt k f x) :=
  regularAt_iff (Local.cob ..)

lemma regular_cob_iff :
    α.Regular k (.cob f) ↔ (letI := α.plots; ∀ x, RegAt k f x) :=
  forall_congr' fun _ => regularAt_cob_iff

lemma nice_local (h : ∀ x, ∃ f, Local c f x ∧ ContinuousAt f x ∧
    (x ∉ B.marks → (letI := α.plots; SmoothAt f x))) : α.Nice c where
  cont {x} g hg := by
    obtain ⟨f, hf, hc, -⟩ := h x
    obtain ⟨a,ha⟩ := hf.const_add hg
    exact (hc.add continuousAt_const).congr ha.symm
  off {x} hx := by
    obtain ⟨f, hf, -, hr⟩ := h x
    exact (regularAt_iff hf).mpr (hr hx)

lemma nice_cob_iff :
    α.Nice (.cob f) ↔ Continuous f ∧ (letI := α.plots; SmoothOn f B.marksᶜ) :=
  ⟨fun h => ⟨continuous_iff_continuousAt.mpr (fun _ => h.cont (Local.cob ..)),
     fun _ hx => regularAt_cob_iff.mp (h.off hx)⟩,
    fun h => nice_local fun _ => ⟨f, Local.cob .., h.1.continuousAt, fun hx => h.2 hx⟩⟩

lemma RegularAt.add (hc : α.RegularAt k c x) (hd : α.RegularAt k d x) :
    α.RegularAt k (c+d) x := by
  let := α.plots
  obtain ⟨f,hf⟩ := α.local_exists c x
  obtain ⟨g,hg⟩ := α.local_exists d x
  exact (regularAt_iff (hf.add hg)).mpr ((hc.reg hf).add (hd.reg hg))

lemma Regular.add (hc : α.Regular k c) (hd : α.Regular k d) :
    α.Regular k (c+d) := fun x => (hc x).add (hd x)

lemma Nice.add (hc : α.Nice c) (hd : α.Nice d) : α.Nice (c+d) := by
  apply nice_local
  intro x
  obtain ⟨f,hf⟩ := α.local_exists c x
  obtain ⟨g,hg⟩ := α.local_exists d x
  exact ⟨_, hf.add hg, (hc.cont hf).add (hd.cont hg),
    fun hx => ((hc.off hx).add (hd.off hx)).reg (hf.add hg)⟩

lemma RegularAt.smul (hc : α.RegularAt k c x) (a : ℂ) :
    α.RegularAt k (a • c) x := by
  let := α.plots
  obtain ⟨f,hf⟩ := α.local_exists c x
  exact (regularAt_iff (hf.smul a)).mpr (regAt_const.mul (hc.reg hf))

lemma Regular.smul (hc : α.Regular k c) (a : ℂ) :
    α.Regular k (a • c) := fun x => (hc x).smul _

lemma Nice.smul (hc : α.Nice c) (a : ℂ) : α.Nice (a • c) := by
  apply nice_local
  intro x
  obtain ⟨f,hf⟩ := α.local_exists c x
  exact ⟨_, hf.smul a, continuousAt_const.mul (hc.cont hf),
    fun hx => ((hc.off hx).smul a).reg (hf.smul a)⟩

lemma RegularAt.sub (hc : α.RegularAt k c x) (hd : α.RegularAt k d x) :
    α.RegularAt k (c-d) x := by simpa [sub_eq_add_neg] using hc.add (hd.smul (-1))

lemma Regular.sub (hc : α.Regular k c) (hd : α.Regular k d) :
    α.Regular k (c-d) := fun x => (hc x).sub (hd x)

lemma Nice.sub (hc : α.Nice c) (hd : α.Nice d) :
    α.Nice (c-d) := by simpa [sub_eq_add_neg] using hc.add (hd.smul (-1))

lemma RegularAt.map (hc : α.RegularAt k c x) (φ : ℂ →L[ℝ] ℂ) :
    α.RegularAt .smooth (c.map φ) x := by
  let := α.plots
  obtain ⟨f,hf⟩ := α.local_exists c x
  exact (regularAt_iff (hf.map φ)).mpr ((smoothAt_clm φ).comp (hc.smooth.reg hf))

lemma Regular.map (hc : α.Regular k c) (φ : ℂ →L[ℝ] ℂ) :
    α.Regular .smooth (c.map φ) := fun x => (hc x).map _

lemma Nice.map (hc : α.Nice c) (φ : ℂ →L[ℝ] ℂ) : α.Nice (c.map φ) := by
  apply nice_local
  intro x
  obtain ⟨f,hf⟩ := α.local_exists c x
  exact ⟨_, hf.map φ, φ.continuous.continuousAt.comp (hc.cont hf),
    fun hx => ((hc.off hx).map φ).reg (hf.map φ)⟩

lemma Regular.star (hc : α.Regular k c) : α.Regular .smooth (Star.star c) :=
  hc.map Complex.conjCLE.toContinuousLinearMap

lemma Nice.star (hc : α.Nice c) : α.Nice (Star.star c) :=
  hc.map Complex.conjCLE.toContinuousLinearMap

lemma regular_self (α : Raw B) : α.Regular .hol α.c := by
  intro x
  let := α.plots
  obtain ⟨e,he⟩ := α.isForm x
  refine (regularAt_iff (show Local α.c (fun y => e y ^ B.k x) x
    from ⟨_, he.nhds, he.prim⟩)).mpr ?_
  exact (α.regAt_chart (centered_chart he) he.mem).pow _

lemma nice_self (α : Raw B) : α.Nice α.c := α.regular_self.nice

/-! ## Flat derivative -/

lemma local_uniformizer (α : Raw B) (hx : x ∉ B.marks) :
    Local α.c (α.uniformizer x) x :=
  ⟨_, (α.centered_uniformizer x).nhds, (α.centered_uniformizer x).regular hx⟩

lemma RegularAt.reg_uniform (h : α.RegularAt k c x) (hf : Local c f x) :
    RegAt k (f ∘ (α.uniformizer x).symm) 0 := by
  let := α.plots
  have hc := α.centered_uniformizer x
  exact RegAt.comp (by rw [hc.symm_zero]; exact h.reg hf)
    (RegAt.of_holAt (α.regAt_symm (centered_chart hc) hc.target))

open scoped Classical in
def D (α : Raw B) (c : Cocycle B.X ℂ) (x : B.X) : ℂ →L[ℝ] ℂ :=
  if x ∈ B.marks then 0
  else fderiv ℝ ((α.local_exists c x).choose ∘ (α.uniformizer x).symm) 0

lemma D_mark (hx : x ∈ B.marks) : α.D c x = 0 := ite_eq_left hx

lemma D_eq (α : Raw B) (hx : x ∉ B.marks) (hf : Local c f x) :
    α.D c x = fderiv ℝ (f ∘ (α.uniformizer x).symm) 0 := by
  rw [D, ite_eq_right hx]
  obtain ⟨a,ha⟩ := hf.const_add (α.local_exists _ _).choose_spec
  have ht : Tendsto (α.uniformizer x).symm (𝓝 0) (𝓝 x) := by
    have hc := α.centered_uniformizer x
    simpa [hc.zero] using (α.uniformizer x).tendsto_symm hc.mem
  rw [(ha.comp_tendsto ht).fderiv_eq]
  exact fderiv_add_const ..

lemma RegularAt.hasF (hc : α.RegularAt k c x) (hx : x ∉ B.marks)
    (hf : Local c f x) :
    HasFDerivAt (f ∘ (α.uniformizer x).symm) (α.D c x) 0 := by
  rw [α.D_eq hx hf]
  exact (hc.reg_uniform hf).differentiableAt.hasFDerivAt

lemma Nice.hasF (hc : α.Nice c) (hx : x ∉ B.marks) (hf : Local c f x) :
    HasFDerivAt (f ∘ (α.uniformizer x).symm) (α.D c x) 0 :=
  (hc.off hx).hasF hx hf

lemma Nice.chain (hc : α.Nice c) {p : ℂ → B.X} {z : ℂ} {A : ℂ →L[ℝ] ℂ}
    (hp : ContinuousAt p z) (hx : p z ∉ B.marks)
    (hf : Local c f (p z)) (hg : Local α.c g (p z))
    (hA : HasFDerivAt (g ∘ p) A z) :
    HasFDerivAt (f ∘ p) ((α.D c (p z)).comp A) z := by
  let w := α.uniformizer (p z)
  have hw : Centered B α.c _ w := α.centered_uniformizer _
  obtain ⟨a,ha⟩ := hg.const_add (α.local_uniformizer hx)
  have hu : HasFDerivAt (w ∘ p) A z :=
    (hA.add_const a).congr_of_eventuallyEq (ha.comp_tendsto hp)
  have h : HasFDerivAt (f ∘ w.symm) (α.D c (p z)) ((w ∘ p) z) := by
    rw [Function.comp_apply, hw.zero]
    exact hc.hasF hx hf
  exact (h.comp z hu).congr_of_eventuallyEq
    ((hp.eventually (w.eventually_left_inverse hw.mem)).mono
      fun _ hy => congrArg f hy.symm)

lemma Nice.chart (hc : α.Nice c) (e : OpenPartialHomeomorph B.X ℂ)
    {z} (hz : z ∈ e.target) (hx : e.symm z ∉ B.marks)
    (hf : Local c f (e.symm z)) (he : Local α.c e (e.symm z)) :
    HasFDerivAt (f ∘ e.symm) (α.D c (e.symm z)) z := by
  simpa using hc.chain (e.symm.continuousAt hz) hx hf he
    ((hasFDerivAt_id _).congr_of_eventuallyEq (e.symm.eventually_left_inverse hz))

lemma Nice.continuousAt_D (hc : α.Nice c) (hx : x ∉ B.marks) :
    ContinuousAt (α.D c) x := by
  obtain ⟨f,hf⟩ := α.local_exists c x
  let w := α.uniformizer x
  have hw : Centered B α.c x w := α.centered_uniformizer _
  have hd : ContinuousAt (fderiv ℝ (f ∘ w.symm)) (w x) := by
    rw [hw.zero]
    exact ((hc.off hx).reg_uniform hf).contDiffAt.continuousAt_fderiv (by simp)
  refine (hd.comp (w.continuousAt hw.mem)).congr ?_
  filter_upwards [hw.nhds, hf.eventually,
    (α.local_uniformizer hx).eventually, B.finite.isClosed.isOpen_compl.mem_nhds hx]
    with y hy hf he hy'
  rw [← w.left_inv hy] at hf he hy'
  exact (hc.chart w (w.map_source hy) hy' hf he).fderiv.trans (congrArg (α.D c) (w.left_inv hy))

lemma Nice.continuousOn_D (hc : α.Nice c) : ContinuousOn (α.D c) B.marksᶜ :=
  fun _ hx => (hc.continuousAt_D hx).continuousWithinAt

lemma D_local_zero (α : Raw B) (h : Local c (fun _ => 0) x) : α.D c x = 0 := by
  by_cases hx : x ∈ B.marks
  · exact D_mark hx
  rw [α.D_eq hx h]
  exact fderiv_const_apply ..

lemma Nice.continuous_D (hc : α.Nice c) (h : Dormant c) : Continuous (α.D c) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ B.marks
  · exact continuousAt_const.congr ((h.local_zero hx).eventually.mono
      fun _ hy => (α.D_local_zero hy).symm)
  · exact hc.continuousAt_D hx

@[simp] lemma D_zero (α : Raw B) : α.D 0 = 0 :=
  funext fun _ => α.D_local_zero Local.zero

lemma Nice.D_add (hc : α.Nice c) (hd : α.Nice d) (x) :
    α.D (c+d) x = α.D c x + α.D d x := by
  by_cases hx : x ∈ B.marks
  · simp [D_mark hx]
  obtain ⟨f,hf⟩ := α.local_exists c x
  obtain ⟨g,hg⟩ := α.local_exists d x
  exact ((hc.add hd).hasF hx (hf.add hg)).unique ((hc.hasF hx hf).add (hd.hasF hx hg))

lemma Nice.D_sub (hc : α.Nice c) (hd : α.Nice d) (x) :
    α.D (c-d) x = α.D c x - α.D d x := by
  rw [eq_sub_iff_add_eq, ← (hc.sub hd).D_add hd, sub_add_cancel]

lemma Nice.D_map (hc : α.Nice c) (φ : ℂ →L[ℝ] ℂ) (x) :
    α.D (c.map φ) x = φ.comp (α.D c x) := by
  by_cases hx : x ∈ B.marks
  · simp [D_mark hx]
  obtain ⟨f,hf⟩ := α.local_exists c x
  exact ((hc.map _).hasF hx (hf.map φ)).unique (φ.hasFDerivAt.comp _ (hc.hasF hx hf))

lemma Nice.D_star (hc : α.Nice c) (x) :
    α.D (Star.star c) x = Complex.conjCLE.toContinuousLinearMap.comp (α.D c x) :=
  hc.D_map Complex.conjCLE.toContinuousLinearMap x

lemma Nice.D_smul (hc : α.Nice c) (a : ℂ) (x) :
    α.D (a • c) x = a • α.D c x :=
  hc.D_map (a • ContinuousLinearMap.id ℝ ℂ) x

lemma D_self (α : Raw B) (hx : x ∉ B.marks) :
    α.D α.c x = ContinuousLinearMap.id ℝ ℂ :=
  (α.nice_self.hasF hx (α.local_uniformizer hx)).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq ((α.uniformizer x).symm.eventually_left_inverse
      (α.centered_uniformizer x).target))

/-! ## Change of surface -/

variable {β : Raw B}

/-- Away from marks, change regularity using the regularity of β. -/
lemma RegularAt.trans_off (hc : β.RegularAt k c x) (h : α.RegularAt k β.c x)
    (hx : x ∉ B.marks) :
    α.RegularAt k c x := by
  intro f hf
  let := α.plots
  have h₁ := h.reg (β.local_uniformizer hx)
  have h₂ := hc.reg_uniform hf
  rw [← (β.centered_uniformizer x).zero] at h₂
  exact (h₂.comp h₁).congr
    (((β.uniformizer x).eventually_left_inverse (β.centered_uniformizer x).mem).mono
      fun _ hy => congrArg f hy)

lemma Nice.trans (hc : β.Nice c) (h : α.Nice β.c) : α.Nice c :=
  ⟨hc.cont, fun _ hx => (hc.off hx).trans_off (h.off hx) hx⟩

lemma Nice.D_trans (hc : β.Nice c) (h : α.Nice β.c) (x) :
    α.D c x = (β.D c x).comp (α.D β.c x) := by
  by_cases hx : x ∈ B.marks
  · simp [D_mark hx]
  obtain ⟨f,hf⟩ := α.local_exists c x
  obtain ⟨g,hg⟩ := α.local_exists β.c x
  apply ((hc.trans h).hasF hx hf).unique
  have hw := α.centered_uniformizer x
  have he := hc.chain ((α.uniformizer x).symm.continuousAt hw.target)
    (hw.symm_zero.symm ▸ hx) (hw.symm_zero.symm ▸ hf) (hw.symm_zero.symm ▸ hg)
    (h.hasF hx hg)
  rwa [hw.symm_zero] at he

lemma hol_of_off {f : B.X → ℂ} (hc : ContinuousAt f x)
    (ho : ∀ᶠ y in 𝓝 x, y ∉ B.marks → (letI := α.plots; HolAt f y)) :
    letI := α.plots; HolAt f x := by
  let := α.plots
  obtain ⟨w,hw⟩ := α.isForm x
  suffices hm : HolAt (f ∘ w.symm) (w x) from
    (hm.comp (α.regAt_chart (centered_chart hw) hw.mem)).congr
      ((w.eventually_left_inverse hw.mem).mono fun _ hy => congrArg f hy)
  rw [holAt_iff]
  have ht := w.tendsto_symm hw.mem
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (ContinuousAt.comp (by rwa [w.left_inv hw.mem]) (w.symm.continuousAt (w.map_source hw.mem)))
  have hx : (B.marks \ {x})ᶜ ∈ 𝓝 x :=
    (B.finite.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ht hx),
    (ht.eventually ho).filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (w.open_target.mem_nhds (w.map_source hw.mem))]
    with z hn hx' ho hz
  have hzm : w.symm z ∉ B.marks := fun h => hx'
    ⟨h, fun he => hn ((w.right_inv hz).symm.trans (congrArg w he))⟩
  exact ((ho hzm).comp (α.regAt_symm (centered_chart hw) hz)).analyticAt.differentiableAt

lemma RegularAt.eventually (h : α.RegularAt k c x) :
    ∀ᶠ y in 𝓝 x, α.RegularAt k c y := by
  let := α.plots
  obtain ⟨f,hf⟩ := α.local_exists c x
  filter_upwards [hf.eventually, (h.reg hf).eventually] with y hf h
  exact (regularAt_iff hf).mpr h

lemma RegularAt.hol_trans (hc : β.RegularAt .hol c x) (h : α.RegularAt .hol β.c x) :
    α.RegularAt .hol c x := by
  intro f hf
  have con : ContinuousAt f x := by
    let := β.plots
    exact (hc.reg hf).continuousAt
  refine hol_of_off con ?_
  filter_upwards [hf.eventually, hc.eventually, h.eventually] with y hf hc h hy
  exact (hc.trans_off h hy).reg hf

lemma Regular.hol_trans (hc : β.Regular .hol c) (h : α.Regular .hol β.c) :
    α.Regular .hol c := fun x => (hc x).hol_trans (h x)

lemma Regular.push (hc : α.Regular k c) (e : Remark B) :
    (e • α).Regular k (e.push c) := by
  intro x
  let y := e⁻¹.homeo x
  let w := α.uniformizer y
  have hw : Centered B α.c y w := α.centered_uniformizer _
  let d := e⁻¹.homeo.transOpenPartialHomeomorph w
  have hd : Centered B (e • α).c x d := Centered.push e hw
  obtain ⟨f,hf⟩ := α.local_exists c y
  have hl : Local (e.push c) (f ∘ e⁻¹.homeo) x := by
    obtain ⟨U,hu,hf⟩ := hf
    exact ⟨_, e⁻¹.homeo.continuous.continuousAt hu, hf.pull (fun _ hz => hz)⟩
  let := (e • α).plots
  apply (regularAt_iff hl).mpr
  have ha : RegAt k (f ∘ w.symm) (d x) := by
    rw [hd.zero]
    exact (hc y).reg_uniform hf
  refine (ha.comp ((e • α).regAt_chart (centered_chart hd) hd.mem).of_holAt).congr ?_
  exact ((e⁻¹.homeo.continuous.tendsto x).eventually
    (w.eventually_left_inverse hw.mem)).mono fun _ hz => congrArg f hz

/-! ## Rigidity -/

private lemma local_zero_of_const (hf : Local c f x) {a}
    (ha : f =ᶠ[𝓝 x] (fun _ => a)) : Local c (fun _ => 0) x := by
  obtain ⟨U,hu,hf⟩ := hf
  exact ⟨_, inter_mem hu ha, (((hf.sub_const a).mono inter_subset_left).congr
    fun _ hy => sub_eq_zero.mpr hy.2)⟩

lemma Regular.eq_zero (hc : α.Regular .hol c) (hx : Local c (fun _ => 0) x) :
    c = 0 := by
  have hl : IsLocallyConstant (Local c (fun _ => 0)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    by_cases hy : Local c (fun _ => 0) y
    · exact hy.eventually.mono fun _ hz => propext (iff_of_true hz hy)
    obtain ⟨f,hf⟩ := α.local_exists c y
    let w := α.uniformizer y
    have hw : Centered B α.c y w := α.centered_uniformizer y
    have ha : AnalyticAt ℂ (f ∘ w.symm) (w y) := by
      rw [hw.zero]
      exact ((hc y).reg_uniform hf).analyticAt
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
    have han : AnalyticOnNhd ℂ (f ∘ w.symm) (Metric.ball (w y) r) := fun _ h => hs h
    filter_upwards [hw.nhds, hf.eventually,
      (w.continuousAt hw.mem) (Metric.ball_mem_nhds _ hr)] with z hz hf' hb
    refine propext (iff_of_false (fun hlz => hy ?_) hy)
    obtain ⟨a,ha⟩ := hlz.const_add hf'
    simp only [zero_add] at ha
    have he := han.eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => a) analyticOnNhd_const (convex_ball _ _).isPreconnected
      (z₀ := w z) hb (ha.comp_tendsto (w.tendsto_symm hz))
    refine local_zero_of_const hf (a := a) ?_
    filter_upwards [hw.nhds, (w.continuousAt hw.mem) (Metric.ball_mem_nhds _ hr)]
      with t ht ht'
    exact (congrArg f (w.left_inv ht)).symm.trans (he ht')
  apply Cocycle.local_ext
  intro y
  obtain ⟨U,hU,h⟩ : Local c (fun _ => 0) y := hl.apply_eq_of_preconnectedSpace x y ▸ hx
  exact ⟨U, hU, fun _ _ p hp => (h p hp).trans (sub_self _)⟩

lemma Regular.D_linear (hc : α.Regular .hol c) (x) (z : ℂ) :
    α.D c x z = z * α.D c x 1 := by
  by_cases hx : x ∈ B.marks
  · simp [D_mark hx]
  obtain ⟨f,hf⟩ := α.local_exists c x
  have hh := ((hc x).reg_uniform hf).analyticAt.differentiableAt.hasDerivAt
  rw [((hc x).hasF hx hf).unique (hh.hasFDerivAt.restrictScalars ℝ)]
  simp

lemma ae_off [Geometry] (α : Raw B) : ∀ᵐ x ∂α.vol, x ∉ B.marks := by
  simpa [ae_iff] using α.areaMeasure.marks

lemma Regular.rigid [Geometry] (hc : α.Regular .hol c)
    {s : Set ℂ} (hs : IsClosed s) (hem : interior s = ∅)
    (h : ∀ᵐ y ∂α.vol, α.D c y 1 ∈ s) : ∃ a ∈ s, c = a • α.c := by
  have hs' (y) (hy : y ∉ B.marks) : α.D c y 1 ∈ s :=
    hs.mem_of_frequently_of_tendsto
      (show ∃ᶠ x in 𝓝 y, α.D c x 1 ∈ s from
        (mem_closure_iff_frequently (s := {x | α.D c x 1 ∈ s})).mp (Measure.dense_of_ae h y))
      ((hc.nice.continuousAt_D hy).clm_apply continuousAt_const)
  obtain ⟨x,hx⟩ := α.ae_off.exists
  obtain ⟨f,hf⟩ := α.local_exists c x
  let w := α.uniformizer x
  have hw : Centered B α.c x w := α.centered_uniformizer x
  have hl : Local α.c w x := α.local_uniformizer hx
  let g := f ∘ w.symm
  have ha : AnalyticAt ℂ g (w x) := by
    rw [hw.zero]; exact ((hc x).reg_uniform hf).analyticAt
  have hz : ∀ᶠ z in 𝓝 (w x), deriv g z ∈ s := by
    have ht := w.tendsto_symm hw.mem
    filter_upwards [w.open_target.mem_nhds (w.map_source hw.mem),
      ht (B.finite.isClosed.isOpen_compl.mem_nhds hx),
      ht.eventually hf.eventually, ht.eventually hl.eventually, ha.eventually_analyticAt]
      with z htz hy hf hl ha
    have hd := hc.nice.chart w htz hy hf hl
    have hv := hs' _ hy
    rw [hd.unique (ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)] at hv
    simpa using hv
  let a := deriv g (w x)
  have heq : ∀ᶠ z in 𝓝 (w x), deriv g z = a := by
    apply ha.deriv.eventually_constant_or_nhds_le_map_nhds.resolve_right
    intro h
    have : a ∈ interior s := mem_interior_iff_mem_nhds.mpr (h (eventually_map.mpr hz))
    rw [hem] at this
    exact this
  let G z := g z - a * z
  have hag : AnalyticAt ℂ G (w x) := ha.sub (analyticAt_const.mul analyticAt_id)
  have ho : analyticOrderAt (deriv G) (w x) = ⊤ := by
    rw [analyticOrderAt_eq_top]
    filter_upwards [heq, ha.eventually_analyticAt] with z he ha
    exact (ha.differentiableAt.hasDerivAt.sub ((hasDerivAt_id' z).const_mul a)).deriv.trans (by simp [he])
  have hg := hag.analyticOrderAt_deriv_add_one.symm
  rw [ho, top_add, analyticOrderAt_eq_top] at hg
  refine ⟨a, hz.self_of_nhds, sub_eq_zero.mp
    ((hc.sub (α.regular_self.smul a)).eq_zero
      (local_zero_of_const (hf.sub (hl.smul a)) (a := G (w x)) ?_))⟩
  filter_upwards [(w.continuousAt hw.mem).eventually hg,
    w.eventually_left_inverse hw.mem] with y hy he
  simpa only [G, g, Function.comp_apply, he] using sub_eq_zero.mp hy

end Raw

end OAI.NumberTheory.Transcendence.Arcs.Surface
