module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Plots
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Model spaces

Between standard finite-dimensional spaces, plot-regularity is equivalent to the standard
notion of smoothness (throughout: **on a neighbourhood**) or holomorphy. Also, regularity of
algebraic operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff

variable {k : Reg}

/-- A splitting of a real vector space through complex coordinate space. -/
structure CnSplit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  inc : E →L[ℝ] Cn n
  proj : Cn n →L[ℝ] E
  proj_inc (x : E) : proj (inc x) = x

attribute [simp] CnSplit.proj_inc

/-- Finite dimensional spaces are retracts. -/
def CnSplit.ofFiniteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CnSplit E :=
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let i : (Fin n → ℝ) →L[ℝ] Cn n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let p : Cn n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j)
  ⟨n, i.comp e.toContinuousLinearMap, e.symm.toContinuousLinearMap.comp p, e.symm_apply_apply⟩

section Model

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
  {f : E → F} {x : E}

section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]

@[fun_prop]
lemma smoothAt_clm (L : E →L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff

@[fun_prop]
lemma smoothAt_cle (L : E ≃L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff

variable [FiniteDimensional ℝ E]

lemma RegAt.smoothNear (hf : RegAt k f x) : SmoothNear f x := by
  let S := CnSplit.ofFiniteDimensional E
  have h : SmoothNear (f ∘ S.proj) (S.inc x) :=
    plotAt_smooth.mp (((S.proj_inc x).symm ▸ hf.smoothAt : SmoothAt f (S.proj (S.inc x))).comp
      (smoothAt_clm S.proj)).plotAt
  refine (h.comp (.of_contDiff S.inc.contDiff)).congr (Eventually.of_forall fun y => ?_)
  exact congrArg f (S.proj_inc y)

lemma RegAt.contDiffAt (hf : RegAt k f x) : ContDiffAt ℝ ∞ f x :=
  hf.smoothNear.contDiffAt

lemma RegAt.differentiableAt (hf : RegAt k f x) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)

lemma smoothAt_iff : SmoothAt f x ↔ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
  ⟨RegAt.smoothNear, SmoothNear.smoothAt⟩

lemma RegOn.contDiffOn {s : Set E} (hf : RegOn k f s) : ContDiffOn ℝ ∞ f s :=
  fun _ hx => (hf hx).contDiffAt.contDiffWithinAt

lemma smoothOn_iff {s : Set E} (hs : IsOpen s) :
    SmoothOn f s ↔ ContDiffOn ℝ ∞ f s :=
  ⟨RegOn.contDiffOn, fun hf _ hx => smoothAt_iff.mpr <|
    (hs.eventually_mem hx).mono fun _ hy => hf.contDiffAt (hs.mem_nhds hy)⟩

lemma forall_smoothAt : (∀ x, SmoothAt f x) ↔ ContDiff ℝ ∞ f := by
  rw [← contDiffOn_univ, ← smoothOn_iff isOpen_univ]
  exact ⟨fun h _ _ => h _, fun h _ => h (mem_univ _)⟩

end Smooth

variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]

lemma holAt_of_smooth_analytic (hs : SmoothAt f x)
    (ha : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y) : HolAt f x := by
  filter_upwards [hs.eventually, ha] with y hs' ha'
  refine ⟨hs'.continuousAt, ?_⟩
  rintro (_|_) _ _ _ _ rfl hp
  · exact hs'.comp_plot hp
  · exact plotAt_hol.mpr (ha'.comp (plotAt_hol.mp hp))

lemma regAt_of_entire (hs : ContDiff ℂ ∞ f) (ha : ∀ x, AnalyticAt ℂ f x) :
    RegAt k f x :=
  (holAt_of_smooth_analytic (smoothAt_of_contDiff (hs.restrict_scalars ℝ))
    (Eventually.of_forall ha)).of_holAt

@[fun_prop]
lemma regAt_clm (L : E →L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt

@[fun_prop]
lemma regAt_cle (L : E ≃L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt

variable [FiniteDimensional ℂ E]

lemma RegAt.analyticAt (hf : HolAt f x) : AnalyticAt ℂ f x := by
  let e : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hf' : HolAt f (e.symm (e x)) := by simpa using hf
  have h : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    plotAt_hol.mp (hf'.comp (regAt_cle _)).plotAt
  exact (h.comp (e.analyticAt x)).congr
    (Eventually.of_forall fun y => congrArg f (e.symm_apply_apply y))

lemma RegOn.analyticOnNhd {s : Set E} (hf : HolOn f s) : AnalyticOnNhd ℂ f s :=
  fun _ hx => (hf hx).analyticAt

variable [CompleteSpace F]

lemma holAt_iff : HolAt f x ↔ AnalyticAt ℂ f x :=
  ⟨RegAt.analyticAt, holAt_of_analyticAt⟩

lemma holOn_iff {s : Set E} : HolOn f s ↔ AnalyticOnNhd ℂ f s :=
  ⟨RegOn.analyticOnNhd, fun hf _ hx => holAt_iff.mpr (hf _ hx)⟩

end Model


/-! ## Algebra operations

These classes allow using e.g. `RegAt.add` uniformly for real smooth addition, complex analytic
addition, or even group laws on manifolds.
-/

class RegAdd (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Add Y] : Prop where
  regAt_add {y : Y × Y} : RegAt k (fun z => z.1 + z.2) y

class RegNeg (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Neg Y] : Prop where
  regAt_neg {y : Y} : RegAt k Neg.neg y

class RegMul (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Mul Y] : Prop where
  regAt_mul {y : Y × Y} : RegAt k (fun z => z.1 * z.2) y

class RegInv₀ (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Zero Y] [Inv Y] : Prop where
  regAt_inv {y : Y} : y ≠ 0 → RegAt k Inv.inv y

class RegSMul (k : Reg) (R Y : Type*) [TopologicalSpace R] [Plots R]
    [TopologicalSpace Y] [Plots Y] [SMul R Y] : Prop where
  regAt_smul {y : R × Y} : RegAt k (fun z => z.1 • z.2) y

variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X}

namespace RegAt

variable {f g : X → Y}

@[fun_prop]
protected lemma add [Add Y] [RegAdd k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x + g x) x :=
  RegAdd.regAt_add.comp (hf.prodMk hg)

@[fun_prop]
protected lemma neg [Neg Y] [RegNeg k Y] (hf : RegAt k f x) :
    RegAt k (fun x => - f x) x :=
  RegNeg.regAt_neg.comp hf

@[fun_prop]
protected lemma sub [AddGroup Y] [RegAdd k Y] [RegNeg k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x - g x) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[fun_prop]
protected lemma mul [Mul Y] [RegMul k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x * g x) x :=
  RegMul.regAt_mul.comp (hf.prodMk hg)

@[fun_prop]
protected lemma inv [Zero Y] [Inv Y] [RegInv₀ k Y] (hf : RegAt k f x) (h : f x ≠ 0) :
    RegAt k (fun x => (f x)⁻¹) x :=
  (RegInv₀.regAt_inv h).comp hf

@[fun_prop]
protected lemma div [GroupWithZero Y] [RegMul k Y] [RegInv₀ k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) (h : g x ≠ 0) :
    RegAt k (fun x => f x / g x) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)

@[fun_prop]
protected lemma pow [Monoid Y] [RegMul k Y] (hf : RegAt k f x) (n : ℕ) :
    RegAt k (fun x => f x ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact regAt_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

@[fun_prop]
protected lemma smul {R : Type*} [TopologicalSpace R] [Plots R] [SMul R Y] [RegSMul k R Y]
    {c : X → R} (hc : RegAt k c x) (hf : RegAt k f x) :
    RegAt k (fun x => c x • f x) x :=
  RegSMul.regAt_smul.comp (hc.prodMk hf)

@[fun_prop]
protected lemma sum [AddCommMonoid Y] [RegAdd k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∑ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

@[fun_prop]
protected lemma prod [CommMonoid Y] [RegMul k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∏ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end RegAt

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A : Type*} [NormedRing A] [Plots A]

section Complex
variable [NormedSpace ℂ E] [IsHolModel E]
  [NormedAlgebra ℂ A] [NormedSpace ℝ A] [IsHolModel A]

instance : RegAdd k E where
  regAt_add := regAt_of_entire (contDiff_fst.add contDiff_snd)
    fun _ => analyticAt_fst.add analyticAt_snd

instance : RegNeg k E where
  regAt_neg := regAt_of_entire contDiff_id.neg fun _ => analyticAt_id.neg

instance : RegMul k A where
  regAt_mul := regAt_of_entire (contDiff_fst.mul contDiff_snd)
    fun _ => analyticAt_fst.mul analyticAt_snd

instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℂ A E] : RegSMul k A E where
  regAt_smul := regAt_of_entire (contDiff_fst.smul contDiff_snd)
    fun _ => analyticAt_fst.smul analyticAt_snd

end Complex

variable [IsSmoothModel E] [NormedAlgebra ℝ A] [IsSmoothModel A]

instance : RegAdd .smooth E where
  regAt_add := smoothAt_of_contDiff (contDiff_fst.add contDiff_snd)

instance : RegNeg .smooth E where
  regAt_neg := smoothAt_of_contDiff contDiff_id.neg

instance : RegMul .smooth A where
  regAt_mul := smoothAt_of_contDiff (contDiff_fst.mul contDiff_snd)

instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E] : RegSMul .smooth A E where
  regAt_smul := smoothAt_of_contDiff (contDiff_fst.smul contDiff_snd)

end

instance : RegInv₀ k ℂ where
  regAt_inv h := (holAt_of_analyticAt (analyticAt_inv h)).of_holAt

instance : RegAdd k ℝ where
  regAt_add := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_add]
    exact regAt_fst.ofReal.add regAt_snd.ofReal

instance : RegNeg k ℝ where
  regAt_neg := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_neg]
    exact regAt_id.ofReal.neg

instance : RegMul k ℝ where
  regAt_mul := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_mul]
    exact regAt_fst.ofReal.mul regAt_snd.ofReal

instance : RegInv₀ k ℝ where
  regAt_inv h := by
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_inv]
    exact regAt_id.ofReal.inv (Complex.ofReal_ne_zero.mpr h)


instance : RegSMul k ℝ ℝ where
  regAt_smul := RegMul.regAt_mul

instance (priority := 900) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] [IsHolModel E] : RegSMul k ℝ E where
  regAt_smul := by
    intro y
    have h : RegAt k (fun z : ℝ × E => (z.1 : ℂ) • z.2) y := regAt_fst.ofReal.smul regAt_snd
    exact h.congr (Eventually.of_forall fun z => IsScalarTower.algebraMap_smul ℂ z.1 z.2)

@[fun_prop]
lemma RegAt.re {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).re) x :=
  (smoothAt_clm Complex.reCLM).comp hf

@[fun_prop]
lemma RegAt.im {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).im) x :=
  (smoothAt_clm Complex.imCLM).comp hf

@[fun_prop]
lemma RegAt.conj {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (starRingEnd ℂ) (f y)) x :=
  (smoothAt_cle Complex.conjCLE).comp hf
end OAI.NumberTheory.Transcendence.Analytic
