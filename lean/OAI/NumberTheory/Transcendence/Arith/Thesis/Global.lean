module

public import OAI.NumberTheory.Transcendence.Arith.Thesis.Local
public import OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! # Global tests and twists

Tests here are pure tensors, basic at almost every place.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace RProd

/- Elementary helpers -/

open scoped RestrictedProduct

lemma continuous_tensor {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)} {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M]
    (ha : ∀ i, IsOpen (A i)) (f : ∀ i, X i → M) (hc : ∀ i, Continuous (f i))
    (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1) :
    Continuous (fun x : Πʳ i, [X i, A i] => ∏ᶠ i, f i (x i)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := {i | x i ∈ A i ∧ ∀ y ∈ A i, f i y = 1}
  have hs : Sᶜ.Finite := x.2.and h
  have nh : {y : Πʳ i, [X i, A i] | ∀ i ∈ S, y i ∈ A i} ∈ 𝓝 x :=
    (RestrictedProduct.isOpen_forall_imp_mem ha).mem_nhds fun i hi => hi.1
  have hf : Continuous (fun y : Πʳ i, [X i, A i] => ∏ i ∈ hs.toFinset, f i (y i)) :=
    continuous_finsetProd _ fun i _ => (hc i).comp (RestrictedProduct.continuous_eval i)
  refine hf.continuousAt.congr ?_
  filter_upwards [nh] with y hy
  refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  rw [hs.coe_toFinset]
  intro i hi his
  exact hi (his.2 _ (hy i his))

end RProd

namespace Adele

instance : MeasurableSpace (Adele K) := borel _
instance : BorelSpace (Adele K) := ⟨rfl⟩

lemma eventually_norm_le (x : Adele K) : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1 := by
  filter_upwards [x.eventually_mem, Place.eventually_not_isInf] with v h hv
  exact (v.mem_subring _).mp h hv

/-- Product of local size bounds. -/
def height (x : Adele K) : ℝ := ∏ᶠ v, max 1 (Place.moduleCharacter v (x v))

@[fun_prop] lemma continuous_height : Continuous (height (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subring (fun v x => max 1 (Place.moduleCharacter v x))
  · intro v; fun_prop
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  exact max_eq_left (pow_le_one₀ (norm_nonneg x) ((v.mem_subring _).mp hx hv))

lemma finite_height (x : Adele K) :
    HasFiniteMulSupport (fun v => max 1 (Place.moduleCharacter v (x v))) :=
  show ∀ᶠ v in cofinite, max 1 (Place.moduleCharacter v (x v)) = 1 by
    filter_upwards [x.eventually_norm_le] with v hv
    exact max_eq_left (pow_le_one₀ (norm_nonneg _) hv)

lemma one_le_height (x : Adele K) : 1 ≤ x.height :=
  one_le_finprod (fun _ => le_max_left ..)

lemma height_pos (x : Adele K) : 0 < x.height :=
  zero_lt_one.trans_le x.one_le_height

end Adele

namespace Idele

instance : MeasurableSpace (Idele K) := borel _
instance : BorelSpace (Idele K) := ⟨rfl⟩

lemma eventually_norm_eq (t : Idele K) : ∀ᶠ v in cofinite, ‖(t v).val‖ = 1 := by
  filter_upwards [t.eventually_mem, Place.eventually_not_isInf] with v h hv
  exact (v.mem_subgroup _).mp h hv

lemma finite_moduleCharacter (t : Idele K) :
    HasFiniteMulSupport (fun v : Place K => v.moduleCharacter (t v)) :=
  show ∀ᶠ v : Place K in cofinite, v.moduleCharacter (t v) = 1 by
    filter_upwards [t.eventually_norm_eq] with v hv
    simp [Place.moduleCharacter_def, hv]

/-- Idelic norm. -/
def moduleCharacter : Idele K →* ℝ where
  toFun t := ∏ᶠ v : Place K, v.moduleCharacter (t v)
  map_one' := by
    change ∏ᶠ v : Place K, v.moduleCharacter 1 = 1
    simp
  map_mul' t u := by
    change ∏ᶠ v : Place K, v.moduleCharacter ((t v).val * (u v).val) = _
    simp_rw [map_mul]
    exact finprod_mul_distrib t.finite_moduleCharacter u.finite_moduleCharacter

lemma moduleCharacter_def (t : Idele K) :
    moduleCharacter t = ∏ᶠ v : Place K, v.moduleCharacter (t v) := rfl

lemma moduleCharacter_pos (t : Idele K) : 0 < moduleCharacter t :=
  lt_of_le_of_ne (finprod_nonneg fun _ => Place.moduleCharacter_nonneg ..)
    ((Group.isUnit t).map moduleCharacter).ne_zero.symm

@[fun_prop] lemma continuous_moduleCharacter : Continuous (moduleCharacter (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subgroup
    (fun v x => v.moduleCharacter x)
  · intro v; fun_prop
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  rw [Place.moduleCharacter_def, (v.mem_subgroup _).mp hx hv, one_pow]

@[simp] lemma moduleCharacter_diag (x : Kˣ) : moduleCharacter (diag x) = 1 := by
  simp_rw [moduleCharacter_def, diag_apply_val, Place.moduleCharacter_def, Place.norm_algebraMap]
  exact Place.finprod_abv_pow_deg x.ne_zero

@[simp] lemma moduleCharacter_single (v : Place K) (x : v.Completionˣ) :
    moduleCharacter (single v x) = v.moduleCharacter x := by
  rw [moduleCharacter_def, finprod_eq_single _ v, single_same]
  intro w h
  rw [single_ne h, Units.val_one, map_one]

/-- Normalized on some compact neighborhood box (suffices by uniqueness of Haar
up to scale). -/
def CorrectVolume (μ : Measure (Idele K)) : Prop :=
  ∃ B : ∀ v : Place K, Set v.Completionˣ, (∀ v, IsCompact (B v)) ∧
    (∀ v, B v ∈ 𝓝 1) ∧ (∀ᶠ v in cofinite, B v = v.subgroup) ∧
    μ {x | ∀ v, x v ∈ B v} = ∏ᶠ v : Place K, v.dmul (B v)

/-- Restricted product multiplicative Haar. -/
def dmul (K : Type*) [Field K] [NumberField K] : Measure (Idele K) :=
  if h : ∃ μ : Measure (Idele K), μ.IsHaarMeasure ∧ CorrectVolume μ
  then h.choose else Measure.haar

instance : (dmul K).IsHaarMeasure := by
  unfold dmul
  split
  · next h => exact h.choose_spec.1
  · infer_instance

variable (K) in
/-- Choice of fundamental domain for principal ideles. -/
def fund : Set (Idele K) :=
  Classical.epsilon fun s => IsFundamentalDomain ((diag (K := K)).range) s (dmul K)

variable (K) in
def classSlice : Measure (Idele K) :=
  (dmul K).restrict (fund K)

instance : SigmaFinite (classSlice K) := by
  unfold classSlice
  infer_instance

/-- Periodization along principal ideles. -/
def periodize {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Idele K → E) (t : Idele K) : E :=
  ∑' x : Kˣ, f (t * diag x)

end Idele

namespace Thesis

variable (K) in
abbrev Tests := ∀ v : Place K, v.Completion → ℂ

/-- Pure tensor. -/
def tensor {M : Type*} [CommMonoid M]
    (f : ∀ v : Place K, v.Completion → M) (x : Adele K) : M :=
  ∏ᶠ v, f v (x v)

def tensorMul {M : Type*} [CommMonoid M]
    (f : ∀ v : Place K, v.Completionˣ → M) (t : Idele K) : M :=
  ∏ᶠ v, f v (t v)

structure Test (f : Tests K) : Prop where
  each : ∀ v : Place K, v.Test (f v)
  basic : ∀ᶠ v in cofinite, f v = v.basic

def hat (f : Tests K) : Tests K :=
  fun v => v.fourier (f v)

def dilate (f : Tests K) (t : Idele K) : Tests K :=
  fun v x => f v ((t v).val * x)

lemma tensor_dilate (f : Tests K) (t : Idele K) (x : Adele K) :
    tensor (dilate f t) x = tensor f (t.toAdele * x) := rfl

variable {f : Tests K}

lemma Test.eventually_one (hf : Test f) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, f v x = 1 := by
  filter_upwards [hf.basic, Place.eventually_not_isInf] with v hv hv' x hx
  rw [hv]
  exact Place.basic_eq_one _ ((v.mem_subring _).mp hx hv')

lemma Test.finite (hf : Test f) (x : Adele K) :
    HasFiniteMulSupport (fun v => f v (x v)) :=
  show ∀ᶠ v in cofinite, f v (x v) = 1 by
    filter_upwards [hf.eventually_one, x.eventually_mem] with v hv hx
    exact hv _ hx

lemma Test.continuous (hf : Test f) : Continuous (tensor f) :=
  RProd.continuous_tensor Place.isOpen_subring f (fun v => (hf.each v).continuous) hf.eventually_one

lemma Test.dilate (hf : Test f) (t : Idele K) : Test (Thesis.dilate f t) where
  each v := (hf.each v).dilate (t v)
  basic := by
    filter_upwards [hf.basic, t.eventually_norm_eq] with v hv ht
    funext x
    rw [Thesis.dilate, hv, Place.basic_dilate _ ht]

/-- Theta sum, including zero. -/
def theta (f : Tests K) (t : Idele K) : ℂ :=
  ∑' x : K, tensor f (t.toAdele * algebraMap K (Adele K) x)

end Thesis

namespace Thesis

def unitOf {F : Type*} [GroupWithZero F] (x : F) : Fˣ :=
  if h : x ≠ 0 then Units.mk0 x h else 1

@[simp] lemma unitOf_val {F : Type*} [GroupWithZero F] (x : Fˣ) :
    unitOf x.val = x := by
  rw [unitOf, dite_eq_left x.ne_zero]; exact Units.ext rfl

lemma val_unitOf {F : Type*} [GroupWithZero F] {x : F} (hx : x ≠ 0) :
    (unitOf x).val = x := by
  rw [unitOf, dite_eq_left hx]; rfl

lemma continuousAt_unitOf {F : Type*} [NormedField F] {x : F} (hx : x ≠ 0) :
    ContinuousAt unitOf x := by
  rw [Units.isEmbedding_val₀.isInducing.continuousAt_iff]
  exact continuousAt_id.congr (by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (val_unitOf hy).symm)

end Thesis
open Thesis

namespace CFT

/-- Test on local units. -/
def Char.unitTest (v : Place K) (χ : Char v.Completionˣ) (x : v.Completion) : ℂ :=
  if ‖x‖ = 1 then (χ (unitOf x) : ℂ) else 0

lemma Char.unitTest_val (v : Place K) (χ : Char v.Completionˣ) (x : v.Completionˣ) :
    χ.unitTest v x = if ‖x.val‖ = 1 then (χ x : ℂ) else 0 := by simp [unitTest]

lemma Char.test_unitTest (v : FinPlace K) (χ : Char (Place.fin v).Completionˣ) :
    (Place.fin v).Test (χ.unitTest (Place.fin v)) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : ‖x‖ = 1
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
      have ho : IsOpen (Metric.sphere (0 : (Place.fin v).Completion) 1) :=
        IsUltrametricDist.isOpen_sphere _ one_ne_zero
      filter_upwards [ho.mem_nhds (x := x) (by simpa),
        (continuousAt_unitOf hx0).eventually
          (χ.locallyConstant.eventually_eq (unitOf x))] with y hy hχ
      simp [unitTest,hx,show ‖y‖ = 1 by simpa using hy,hχ]
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_ne_nhds hx)]
      with y hy
    simp [unitTest,hx,hy]
  · refine .of_support_subset_isCompact (isCompact_sphere 0 1) ?_
    intro x hx
    by_contra hn
    exact hx (ite_eq_right (by simpa using hn))

namespace Hecke

variable (ψ : Hecke K)

/-- χ times |·|^s. -/
def zetaTwist (s : ℂ) : Idele K →* ℂ where
  toFun t := (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s
  map_one' := by simp
  map_mul' t u := by
    rw [map_mul, map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (Idele.moduleCharacter_pos _).le (Idele.moduleCharacter_pos _).le]
    exact mul_mul_mul_comm (ψ t : ℂ) (ψ u : ℂ) _ _

lemma zetaTwist_apply (s : ℂ) (t) :
    ψ.zetaTwist s t = (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s := rfl

@[fun_prop] lemma continuous_zetaTwist (s : ℂ) : Continuous (ψ.zetaTwist s) :=
  (continuous_subtype_val.comp ψ.continuous).mul
    ((Complex.continuous_ofReal.comp Idele.continuous_moduleCharacter).cpow continuous_const
      (fun t => Complex.ofReal_mem_slitPlane.mpr (Idele.moduleCharacter_pos t)))

@[simp] lemma zetaTwist_diag (s) (x : Kˣ) : ψ.zetaTwist s (Idele.diag x) = 1 := by
  simp [zetaTwist_apply]

def localTwist (v : Place K) (s : ℂ) : v.Completionˣ →* ℂ :=
  (ψ.zetaTwist s).comp (Idele.single v)

lemma localTwist_apply (v : Place K) (s) (x) :
    ψ.localTwist v s x = (ψ.component v x : ℂ) * (v.moduleCharacter x : ℂ)^s := by
  rw [localTwist, MonoidHom.comp_apply, zetaTwist_apply, Idele.moduleCharacter_single]
  rfl

@[fun_prop] lemma continuous_localTwist (v : Place K) (s : ℂ) :
    Continuous (ψ.localTwist v s) :=
  (ψ.continuous_zetaTwist s).comp (Idele.continuous_single v)

/-- Local zeta integral. -/
def localZeta (v : Place K) (f : v.Completion → ℂ) (s : ℂ) : ℂ :=
  ∫ x : v.Completionˣ, f x * ψ.localTwist v s x ∂v.dmul

/-- Mellin integral of theta over idele classes. -/
def thetaZeta (f : Tests K) (s : ℂ) : ℂ :=
  ∫ t : Idele K, theta f t * ψ.zetaTwist s t ∂Idele.classSlice K

end Hecke
end CFT
end OAI.NumberTheory.Transcendence.Arith
