module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotCat
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Wirtinger
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-! # Complex conjugation and antiholomorphic maps

The space `Conjugate X` has the same underlying topological space, with
holomorphic plots conjugated.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open Wirtinger
open scoped QuickTower

/-! ## Antiholomorphic maps on models -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]

/-- Every point near x has a conjugate-linear derivative. -/
@[expose] def ModelAntiAt (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ IsMinus (fderiv ℝ f y)

namespace ModelAntiAt

variable {f : E → F} {g : F → G} {x : E}

theorem differentiableAt (h : ModelAntiAt f x) : DifferentiableAt ℝ f x :=
  (Eventually.self_of_nhds h).1

theorem continuousAt (h : ModelAntiAt f x) : ContinuousAt f x := h.differentiableAt.continuousAt

theorem comp_analytic [CompleteSpace F] (hg : ModelAntiAt g (f x)) (hf : AnalyticAt ℂ f x) :
    ModelAntiAt (g ∘ f) x := by
  filter_upwards [hf.eventually_analyticAt, hf.continuousAt.tendsto.eventually hg] with y hf hg
  have hd := hf.differentiableAt.restrictScalars ℝ
  refine ⟨hg.1.comp y hd, ?_⟩
  rw [fderiv_comp y hg.1 hd]
  exact hg.2.comp (isPlus_fderiv hf.differentiableAt)

theorem analytic_comp [CompleteSpace G] (hf : ModelAntiAt f x) (hg : AnalyticAt ℂ g (f x)) :
    ModelAntiAt (g ∘ f) x := by
  filter_upwards [hf, hf.continuousAt.tendsto.eventually hg.eventually_analyticAt] with y hf hg
  have hd := hg.differentiableAt.restrictScalars ℝ
  refine ⟨hd.comp y hf.1, ?_⟩
  rw [fderiv_comp y hd hf.1]
  exact (isPlus_fderiv hg.differentiableAt).comp_minus hf.2

theorem comp [FiniteDimensional ℂ E] [CompleteSpace G]
    (hg : ModelAntiAt g (f x)) (hf : ModelAntiAt f x) :
    AnalyticAt ℂ (g ∘ f) x := by
  rw [analyticAt_iff]
  filter_upwards [hf, hf.continuousAt.tendsto.eventually hg] with y hf hg
  rw [Wirtinger.differentiableAt_iff (hg.1.comp y hf.1), minus_eq_zero, fderiv_comp y hg.1 hf.1]
  exact hg.2.comp_minus hf.2

theorem of_isMinus {T : E →L[ℝ] F} (h : IsMinus T) : ModelAntiAt T x :=
  .of_forall fun _ => ⟨T.differentiableAt, by rwa [T.fderiv]⟩

end ModelAntiAt

theorem modelAntiAt_star [StarAddMonoid E] [StarModule ℝ E] [StarModule ℂ E] [ContinuousStar E]
    {x : E} : ModelAntiAt star x := by
  apply ModelAntiAt.of_isMinus (T := (starL' ℝ).toContinuousLinearMap)
  intro v
  change star _ = -(_ • star v)
  simp [star_smul]

end

variable {k : Reg} {m n : ℕ}

theorem ModelRegAt.conjugating {f : Cn m → Cn n} {x} (h : ModelRegAt k f x) :
    ModelRegAt k (star ∘ f ∘ star) (star x) := by
  replace h : ModelRegAt k f (star (star x)) := by simpa
  cases k with
  | smooth =>
    have hs {p : ℕ} {y : Cn p} : SmoothNear star y :=
      .of_contDiff (starL' ℝ).contDiff
    exact hs.comp (SmoothNear.comp h hs)
  | hol =>
    exact modelAntiAt_star.comp (modelAntiAt_star.analytic_comp h)

/-! ## Conjugate plots -/

/-- Same underlying topological space, conjugated plots. -/
@[expose] def Conjugate (X : Type*) := X

namespace Conjugate

variable {X : Type*}

/-- The canonical antiholomorphic map to the conjugate space. -/
@[expose] def up : X → Conjugate X := id

/-- The canonical antiholomorphic map from the conjugate space. -/
@[expose] def down : Conjugate X → X := id

@[simp] theorem down_up (x : X) : down (up x) = x := rfl
@[simp] theorem up_down (x : Conjugate X) : up (down x) = x := rfl

variable [TopologicalSpace X]

instance : TopologicalSpace (Conjugate X) := ‹TopologicalSpace X›

@[expose] def homeomorph : X ≃ₜ Conjugate X :=
  { Homeomorph.refl X with toFun := up, invFun := down }

@[simp] theorem coe_homeomorph : ⇑(homeomorph (X := X)) = up := rfl
@[simp] theorem coe_homeomorph_symm : ⇑(homeomorph (X := X)).symm = down := rfl

@[fun_prop] theorem continuous_up : Continuous (up (X := X)) := homeomorph.continuous
@[fun_prop] theorem continuous_down : Continuous (down (X := X)) := homeomorph.symm.continuous

variable [Plots X]

@[no_expose] instance : Plots (Conjugate X) where
  PlotAt k _ f t := PlotAt k (down ∘ f ∘ star) (star t)
  congr := by
    intro k n f g t h he
    have he' : f =ᶠ[𝓝 (star (star t))] g := by simpa
    exact h.congr ((he'.comp_tendsto (continuous_star.tendsto _)).fun_comp _)
  eventually h := (continuous_star.tendsto _).eventually h.eventually
  continuousAt h := by
    simpa [Function.comp_def] using continuous_up.continuousAt.comp
      (h.continuousAt.comp continuous_star.continuousAt)
  const := Plots.const
  mono h le := h.mono le
  precomp := by
    intro k m n f g t h hg
    have ht : (star ∘ g ∘ star) (star t) = star (g t) := by simp
    rw [← ht] at h
    simpa [Function.comp_def] using h.precomp hg.conjugating

theorem plotAt_iff {f : Cn n → Conjugate X} {t} :
    PlotAt k f t ↔ PlotAt k (down ∘ f ∘ star) (star t) := Iff.rfl

theorem plotAt_up_star {f : Cn n → X} {t} :
    PlotAt k (up ∘ f ∘ star) (star t) ↔ PlotAt k f t := by
  rw [plotAt_iff]; simp [Function.comp_def]

end Conjugate

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {Z : Type*} [TopologicalSpace Z] [Plots Z]

/-- Antiholomorphic near a point. Compare `HolAt`; the only difference is a
conjugation in the plot test. See also `antiAt_iff_up`. -/
@[expose] def AntiAt (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃k : Reg⦄ ⦃n : ℕ⦄ ⦃p : Cn n → X⦄ ⦃t : Cn n⦄,
      p t = y → PlotAt k p t → PlotAt k (f ∘ p ∘ star) (star t)

@[expose] def AntiOn (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → AntiAt f x

variable {f f' : X → Y} {g : Y → Z} {x : X}

theorem AntiAt.continuousAt (h : AntiAt f x) : ContinuousAt f x := (Eventually.self_of_nhds h).1

theorem AntiAt.eventually (h : AntiAt f x) : ∀ᶠ y in 𝓝 x, AntiAt f y :=
  eventually_eventually_nhds.mpr h

theorem AntiAt.comp_plot {p : Cn n → X} {t : Cn n} (h : AntiAt f (p t)) (hp : PlotAt k p t) :
    PlotAt k (f ∘ p ∘ star) (star t) :=
  (Eventually.self_of_nhds h).2 rfl hp

theorem antiAt_const {y : Y} : AntiAt (fun _ => y) x :=
  .of_forall fun _ => ⟨continuousAt_const, fun _ _ _ _ _ _ => Plots.const⟩

theorem AntiAt.smoothAt (h : AntiAt f x) : SmoothAt f x := by
  filter_upwards [h.eventually] with y h
  refine ⟨h.continuousAt, ?_⟩
  rintro k hk n p t rfl hp
  obtain rfl := Reg.le_smooth.mp hk
  have hs : ModelRegAt .smooth star t := SmoothNear.of_contDiff (starL' ℝ).contDiff
  simpa [Function.comp_def] using (h.comp_plot hp).precomp hs

theorem AntiAt.comp (hg : AntiAt g (f x)) (hf : AntiAt f x) : HolAt (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg] with y hf hg
  refine ⟨hg.1.comp hf.continuousAt, ?_⟩
  rintro _ _ _ _ _ rfl hp
  simpa [Function.comp_def] using hg.2 (by simp) (hf.comp_plot hp)

theorem AntiAt.comp_hol (hg : AntiAt g (f x)) (hf : HolAt f x) : AntiAt (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg] with y hf hg
  refine ⟨hg.1.comp hf.continuousAt, ?_⟩
  rintro _ _ p _ rfl hp
  exact hg.2 (p := f ∘ p) rfl (hf.comp_plot_of_le (Reg.le_hol _) hp)

theorem RegAt.comp_anti (hg : HolAt g (f x)) (hf : AntiAt f x) : AntiAt (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg] with y hf hg
  refine ⟨hg.1.comp hf.continuousAt, ?_⟩
  rintro _ _ _ _ rfl hp
  exact hg.2 (Reg.le_hol _) (by simp) (hf.comp_plot hp)

open Conjugate

theorem antiAt_up : AntiAt up x :=
  .of_forall fun _ => ⟨continuous_up.continuousAt, fun _ _ _ _ _ hp => plotAt_up_star.mpr hp⟩

theorem antiAt_down {z : Conjugate X} : AntiAt down z :=
  .of_forall fun _ => ⟨continuous_down.continuousAt, fun _ _ _ _ _ hp => plotAt_iff.mp hp⟩

theorem antiAt_iff_up : AntiAt f x ↔ HolAt (up ∘ f) x :=
  ⟨antiAt_up.comp, fun h => antiAt_down.comp_hol h⟩

theorem antiAt_iff_down : AntiAt f x ↔ HolAt (f ∘ down) (up x) :=
  ⟨fun h => h.comp antiAt_down, fun h => h.comp_anti antiAt_up⟩

theorem holAt_iff_up : HolAt f x ↔ AntiAt (up ∘ f) x :=
  ⟨antiAt_up.comp_hol, fun h => antiAt_down.comp h⟩

theorem holAt_iff_down : HolAt f x ↔ AntiAt (f ∘ down) (up x) :=
  ⟨fun h => h.comp_anti antiAt_down, fun h => h.comp antiAt_up⟩

theorem AntiAt.congr (h : AntiAt f x) (he : f =ᶠ[𝓝 x] f') : AntiAt f' x :=
  antiAt_iff_up.mpr ((antiAt_iff_up.mp h).congr (he.fun_comp up))

theorem regAt_conjugate_iff : RegAt k (up ∘ f ∘ down) (up x) ↔ RegAt k f x := by
  cases k with
  | hol => rw [← antiAt_iff_up, ← holAt_iff_down]
  | smooth =>
    exact ⟨fun h => antiAt_down.smoothAt.comp (h.comp antiAt_up.smoothAt),
      fun h => antiAt_up.smoothAt.comp (h.comp antiAt_down.smoothAt)⟩

variable {s t : Set X} {u : Set Y}

theorem AntiOn.antiAt (h : AntiOn f s) (hx : x ∈ s) : AntiAt f x := h hx
theorem AntiOn.smoothOn (h : AntiOn f s) : SmoothOn f s := fun _ hx => (h hx).smoothAt
theorem AntiOn.continuousOn (h : AntiOn f s) : ContinuousOn f s := h.smoothOn.continuousOn
theorem AntiOn.mono (h : AntiOn f s) (ht : t ⊆ s) : AntiOn f t := fun _ hx => h (ht hx)
theorem AntiOn.congr (h : AntiOn f s) (hs : IsOpen s) (he : EqOn f f' s) : AntiOn f' s :=
  fun _ hx => (h hx).congr ((hs.eventually_mem hx).mono fun _ hy => he hy)

theorem AntiOn.comp (hg : AntiOn g u) (hf : AntiOn f s) (hm : MapsTo f s u) : HolOn (g ∘ f) s :=
  fun _ hx => (hg (hm hx)).comp (hf hx)
theorem AntiOn.comp_hol (hg : AntiOn g u) (hf : HolOn f s) (hm : MapsTo f s u) :
    AntiOn (g ∘ f) s := fun _ hx => (hg (hm hx)).comp_hol (hf hx)
theorem RegOn.comp_anti (hg : HolOn g u) (hf : AntiOn f s) (hm : MapsTo f s u) :
    AntiOn (g ∘ f) s := fun _ hx => (hg (hm hx)).comp_anti (hf hx)

theorem antiOn_const {y : Y} : AntiOn (fun _ => y) s := fun _ _ => antiAt_const
theorem antiOn_up : AntiOn up s := fun _ _ => antiAt_up
theorem antiOn_down {s : Set (Conjugate X)} : AntiOn down s := fun _ _ => antiAt_down

theorem antiAt_cn {p : Cn n → X} {t} :
    AntiAt p t ↔ HolAt (p ∘ star) (star t) := by
  rw [antiAt_iff_up, regAt_cn, regAt_cn, Conjugate.plotAt_iff]
  rfl

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

theorem ModelAntiAt.congr {f g : E → F} {x} (h : ModelAntiAt f x) (he : f =ᶠ[𝓝 x] g) :
    ModelAntiAt g x := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y h he
  change f =ᶠ[𝓝 y] g at he
  exact ⟨h.1.congr_of_eventuallyEq he.symm, by rw [← he.fderiv_eq]; exact h.2⟩

variable [Plots F] [IsHolModel F] [CompleteSpace F]

private theorem anti_cn_iff {p : Cn n → F} {t} : AntiAt p t ↔ ModelAntiAt p t := by
  rw [antiAt_cn, regAt_cn, plotAt_hol]
  constructor
  · intro h
    exact (modelAntiAt_star.analytic_comp h).congr (.of_forall fun _ => by simp)
  · intro h
    exact (show ModelAntiAt p (star (star t)) by simpa).comp modelAntiAt_star

variable [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]

theorem antiAt_iff_model {f : E → F} {x} : AntiAt f x ↔ ModelAntiAt f x := by
  let := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  constructor
  · intro h
    replace h : AntiAt f (e.symm (e x)) := by simpa
    exact ((anti_cn_iff.mp (h.comp_hol (regAt_cle e.symm))).comp_analytic (e.analyticAt x)).congr
      (.of_forall fun _ => by simp)
  · intro h
    replace h : ModelAntiAt f (e.symm (e x)) := by simpa
    exact ((anti_cn_iff.mpr (h.comp_analytic (e.symm.analyticAt _))).comp_hol (regAt_cle e)).congr
      (.of_forall fun _ => by simp)

theorem AntiAt.isMinus_fderiv {f : E → F} {x} (h : AntiAt f x) :
    IsMinus (fderiv ℝ f x) :=
  (Eventually.self_of_nhds (antiAt_iff_model.mp h)).2

theorem antiAt_star [StarAddMonoid E] [StarModule ℝ E] [StarModule ℂ E] [ContinuousStar E]
    {x : E} : AntiAt star x :=
  letI := FiniteDimensional.complete ℂ E
  antiAt_iff_model.mpr modelAntiAt_star

end

open scoped ComplexConjugate

theorem antiAt_conj {z : ℂ} : AntiAt conj z := antiAt_star

theorem AntiAt.conj {f : X → ℂ} (h : AntiAt f x) :
    HolAt (fun x => conj (f x)) x := antiAt_conj.comp h

theorem antiAt_iff_conj {f : X → ℂ} :
    AntiAt f x ↔ HolAt (fun x => conj (f x)) x :=
  ⟨AntiAt.conj, fun h => by simpa [Function.comp_def] using antiAt_conj.comp_hol h⟩

theorem antiAt_subtype {p : Y → Prop} {h : X → Subtype p} :
    AntiAt h x ↔ AntiAt (Subtype.val ∘ h) x := by
  rw [antiAt_iff_down, antiAt_iff_down, regAt_subtype]; rfl

theorem antiAt_prod {h : X → Y × Z} :
    AntiAt h x ↔ AntiAt (Prod.fst ∘ h) x ∧ AntiAt (Prod.snd ∘ h) x := by
  rw [antiAt_iff_down, antiAt_iff_down, antiAt_iff_down, regAt_prod]; rfl

theorem AntiAt.prodMk {h : X → Z} (hf : AntiAt f x) (hh : AntiAt h x) :
    AntiAt (fun x => (f x, h x)) x :=
  antiAt_prod.mpr ⟨hf,hh⟩

theorem antiAt_pi {ι : Type*} [Finite ι] {T : ι → Type*}
    [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)] {h : X → ∀ i, T i} :
    AntiAt h x ↔ ∀ i, AntiAt (fun x => h x i) x := by
  simp only [antiAt_iff_down]
  rw [regAt_pi]; rfl

namespace RegChart
variable (e : RegChart k X Y)

@[expose] def conjugate : RegChart k (Conjugate X) (Conjugate Y) where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph
  regOn := fun z h => (regAt_conjugate_iff (f := e) (x := down z)).mpr (e.regOn h)
  regOn_symm := fun z h => (regAt_conjugate_iff (f := e.symm) (x := down z)).mpr (e.regOn_symm h)

@[simp] theorem coe_conjugate : ⇑e.conjugate = up ∘ e ∘ down := rfl
@[simp] theorem conjugate_symm : e.conjugate.symm = e.symm.conjugate := rfl
@[simp] theorem conjugate_source : e.conjugate.source = down ⁻¹' e.source := rfl
@[simp] theorem conjugate_target : e.conjugate.target = down ⁻¹' e.target := rfl

end RegChart

namespace Conjugate

@[expose] def double (X : Type*) [TopologicalSpace X] [Plots X] :
    Chart X (Conjugate (Conjugate X)) :=
  RegChart.ofHomeomorph (homeomorph.trans homeomorph)
    (fun x => (antiAt_up.comp (antiAt_up (x := x)) :))
    (fun z => (antiAt_down.comp (antiAt_down (z := z)) :))

@[expose] def cnChart (n : ℕ) : Chart (Conjugate (Cn n)) (Cn n) :=
  RegChart.ofHomeomorph (homeomorph.symm.trans (starL' ℝ).toHomeomorph)
    (fun _ => antiAt_star.comp antiAt_down)
    (fun x => (antiAt_up.comp (antiAt_star (x := x)) :))

end Conjugate

theorem HasDim.up (h : HasDim x n) : HasDim (up x) n := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.conjugate.trans (cnChart n), he, trivial⟩

theorem HasDim.down {z : Conjugate X} (h : HasDim z n) : HasDim (down z) n :=
  ((double X).hasDim_iff (x := Conjugate.down z) trivial).mp h.up

instance [CManifold X] : CManifold (Conjugate X) where
  exists_dim z := ⟨_,(hasDim_cdim (down z)).up⟩

theorem PureDim.conjugate (h : PureDim X n) : PureDim (Conjugate X) n :=
  fun z => (h (down z)).up

section
variable (W : Type*) [TopologicalSpace W]

instance [T2Space W] : T2Space (Conjugate W) := ‹T2Space W›
instance [CompactSpace W] : CompactSpace (Conjugate W) := ‹CompactSpace W›
instance [SecondCountableTopology W] :
    SecondCountableTopology (Conjugate W) :=
  ‹SecondCountableTopology W›

end

namespace PlotCat

open CategoryTheory

universe u

@[expose, implicit_reducible] def conjugation (k : Reg) : PlotCat.{u} k ⥤ PlotCat k where
  obj A := of k (Conjugate A)
  map f := ofHom (up ∘ f ∘ down)
    (fun z => regAt_conjugate_iff.mpr (f.regAt (down z)))
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem conjugation_map {A B : PlotCat.{u} k} (f : A ⟶ B) :
    ⇑((conjugation k).map f) = up ∘ f ∘ down := rfl

end PlotCat

end OAI.NumberTheory.Transcendence.Analytic
