module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module

/-!
# Alexander fibers

Linear algebra setup for Paper 5 and its companion results on curves
(`unipotent-period-fields-and-domination-of-curves`, esp. Section 3).
A possibly degenerate alternating form `b : SurfaceForm k H`, intended as intersection.
Hypothesis `b.Good` for finite dimension and perfection.
Its inverse gives the relation tensor `b.rel`.
Relative and absolute infinitesimal Alexander modules at a test argument
`t : Dual k H` are `b.V t` and `b.W t` (fiber interpretation away from zero).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

open Module
open scoped TensorProduct
open scoped Classical

/-- Alternating form. -/
structure SurfaceForm (k H : Type*) [Field k] [AddCommGroup H] [Module k H] where
  prod : H →ₗ[k] H →ₗ[k] k
  alt (x : H) : prod x x = 0

namespace SurfaceForm
variable {k H : Type*} [Field k] [AddCommGroup H] [Module k H]
variable (b : SurfaceForm k H)

instance : Zero (SurfaceForm k H) := ⟨⟨0, fun _ => rfl⟩⟩

attribute [simp] alt

theorem skew (x y : H) : b.prod x y = -b.prod y x := by
  have := b.alt (x + y)
  simpa [map_add, LinearMap.add_apply, add_comm (b.prod y x), ← eq_neg_iff_add_eq_zero] using this

/-- Lower an index; `b.flat x y = b.prod y x`. -/
def flat : H →ₗ[k] Dual k H := b.prod.flip

@[simp]
lemma flat_apply (x y : H) : b.flat x y = b.prod y x := rfl

/-- Finite dimensional and perfect. -/
class Good : Prop where
  finite' : Module.Finite k H
  bijective : Function.Bijective b.flat

lemma finite [b.Good] : Module.Finite k H := Good.finite' (b:=b)

lemma good_of_injective [Module.Finite k H] (h : Function.Injective b.flat) : b.Good :=
  ⟨inferInstance, h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).mp h⟩

def flatEquiv [b.Good] : H ≃ₗ[k] Dual k H :=
  LinearEquiv.ofBijective _ (Good.bijective (b:=b))

lemma flat_injective [b.Good] : Function.Injective b.flat := b.flatEquiv.injective

@[ext]
-- extensionality in H for a fixed form cannot be a global ext lemma.
theorem ext_form (b' : SurfaceForm k H) (e : b.prod = b'.prod) : b = b' := by
  cases b; cases b'; cases e; rfl

theorem ext [b.Good] {x y : H} (h : ∀ z, b.prod z x = b.prod z y) : x = y :=
  b.flat_injective (LinearMap.ext h)

/-- Raise an index using alternating form, zero in degenerate case. -/
def sharp : Dual k H →ₗ[k] H :=
  if _ : b.Good then b.flatEquiv.symm else 0

lemma sharp_eq [b.Good] :
    b.sharp = b.flatEquiv.symm.toLinearMap := dite_eq_left (by infer_instance)

@[simp]
lemma flat_sharp [b.Good] (t : Dual k H) : b.flat (b.sharp t) = t := by
  rw [b.sharp_eq]
  exact b.flatEquiv.apply_symm_apply _

@[simp]
lemma sharp_flat [b.Good] (x : H) : b.sharp (b.flat x) = x :=
  b.flat_injective (by simp)

lemma sharp_injective [b.Good] : Function.Injective b.sharp := fun _ _ h => by
  simpa using congrArg b.flat h

@[simp]
lemma prod_sharp [b.Good] (x : H) (t : Dual k H) : b.prod x (b.sharp t) = t x :=
  congrArg (fun f : Dual k H => f x) (b.flat_sharp t)

@[simp]
lemma sharp_prod [b.Good] (t : Dual k H) (x : H) : b.prod (b.sharp t) x = -(t x) := by
  rw [b.skew, b.prod_sharp]

lemma sharp_alt (t : Dual k H) : t (b.sharp t) = 0 := by
  by_cases h : b.Good
  · rw [← b.prod_sharp _ t, b.alt]
  simp [sharp, h]

lemma sharp_skew (t u : Dual k H) : t (b.sharp u) = -(u (b.sharp t)) := by
  by_cases h : b.Good
  · rw [← b.prod_sharp _ t, b.sharp_prod]
  simp [sharp, h]

/-! ## Relation tensor -/

def contractEquiv [Module.Finite k H] : H ⊗[k] H ≃ₗ[k] (Dual k H →ₗ[k] H) :=
  (TensorProduct.congr (Module.evalEquiv k H) (LinearEquiv.refl _ _)).trans
    (dualTensorHomEquiv k _ _)

/-- Contract first factor. -/
def contract (t : Dual k H) : H ⊗[k] H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ TensorProduct.map t LinearMap.id

@[simp] lemma contract_tmul (t : Dual k H) (x y : H) :
    contract t (x ⊗ₜ[k] y) = t x • y := rfl

lemma contractEquiv_apply [Module.Finite k H] (p : H ⊗[k] H) (t : Dual k H) :
    contractEquiv p t = contract t p := by
  induction p using TensorProduct.inductionOn with
  | tmul => rfl
  | add _ _ ih ik => simp [ih, ik]

lemma contract_ext [Module.Finite k H] {p q : H ⊗[k] H}
    (e : ∀ t, contract t p = contract t q) : p = q :=
  contractEquiv.injective (LinearMap.ext fun _ => by simpa only [contractEquiv_apply] using e _)

/-- The relation tensor, characterized by `contract_rel`. -/
def rel : H ⊗[k] H :=
  if _ : b.Good then
    have := b.finite
    contractEquiv.symm b.sharp
  else 0

@[simp]
lemma contract_rel (t : Dual k H) : contract t b.rel = b.sharp t := by
  by_cases h : b.Good
  · have := b.finite
    rw [rel, dite_eq_left h, ← contractEquiv_apply, LinearEquiv.apply_symm_apply]
  · simp [rel, h, sharp]

lemma contract_comm (p : H ⊗[k] H) (t u : Dual k H) :
    u (contract t ((TensorProduct.comm k _ _) p)) = t (contract u p) := by
  induction p using TensorProduct.inductionOn with
  | tmul => simp [mul_comm]
  | add _ _ ih ik => simp [ih, ik]

lemma rel_skew :
    TensorProduct.comm k _ _ b.rel = -b.rel := by
  by_cases h : b.Good
  · have := b.finite
    apply contract_ext; intro t
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro u
    rw [map_sub, sub_eq_zero, map_neg, map_neg, contract_comm, contract_rel, contract_rel]
    exact b.sharp_skew _ _
  · simp [rel, h]

/-! ## Fibers -/

def sheet (t : Dual k H) : Submodule k H := k ∙ b.sharp t

/-- Relative Alexander fiber `H / k ∂t`. -/
def V (t : Dual k H) := H ⧸ b.sheet t

instance (t : Dual k H) : AddCommGroup (b.V t) := inferInstanceAs (AddCommGroup (H ⧸ b.sheet t))
instance (t : Dual k H) : Module k (b.V t) := inferInstanceAs (Module k (H ⧸ b.sheet t))
instance [Module.Finite k H] (t : Dual k H) : Module.Finite k (b.V t) :=
  inferInstanceAs (Module.Finite k (H ⧸ b.sheet t))

variable (t : Dual k H)
variable {M : Type*} [AddCommGroup M] [Module k M]

/-- Class in relative Alexander. -/
def mkV : H →ₗ[k] b.V t := (b.sheet t).mkQ

lemma mkV_surj : Function.Surjective (b.mkV t) := (b.sheet t).mkQ_surjective

lemma mkV_eq_zero {x : H} : b.mkV t x = 0 ↔ x ∈ k ∙ b.sharp t :=
  Submodule.Quotient.mk_eq_zero (b.sheet t)

@[simp]
lemma mkV_sharp : b.mkV t (b.sharp t) = 0 :=
  b.mkV_eq_zero _ |>.mpr (Submodule.mem_span_singleton_self _)

def liftV (f : H →ₗ[k] M) (h : f (b.sharp t) = 0) : b.V t →ₗ[k] M :=
  (b.sheet t).liftQ f ((Submodule.span_singleton_le_iff_mem _ _).mpr h)

@[simp]
lemma liftV_mkV (f : H →ₗ[k] M) (h : f (b.sharp t) = 0) (x : H) :
    b.liftV t f h (b.mkV t x) = f x := rfl

/-- Boundary on relative Alexander. -/
def bd : Dual k (b.V t) := b.liftV t t (b.sharp_alt t)

@[simp]
lemma bd_mkV (x : H) : b.bd t (b.mkV t x) = t x := rfl

/-- Absolute Alexander fiber, the cycles in the relative. -/
def W := LinearMap.ker (b.bd t)

lemma mem_W (x : b.V t) : x ∈ b.W t ↔ b.bd t x = 0 := Iff.rfl

@[simp]
lemma bd_cycle (x : b.W t) : b.bd t x = 0 := x.property

def mkW : LinearMap.ker t →ₗ[k] b.W t :=
  ((b.mkV t).comp (LinearMap.ker t).subtype).codRestrict _ (fun x => x.property)

@[simp]
lemma mkW_val (x : LinearMap.ker t) : (b.mkW t x : b.V t) = b.mkV t x := rfl

lemma mkW_surj : Function.Surjective (b.mkW t) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := b.mkV_surj t y
  exact ⟨⟨x,hy⟩, rfl⟩

/-- Arbitrary linear representative. -/
def repr : b.V t →ₗ[k] H := ((b.mkV t).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (b.mkV_surj t))).choose

@[simp]
lemma mkV_repr (x : b.V t) : b.mkV t (b.repr t x) = x :=
  LinearMap.congr_fun ((b.mkV t).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (b.mkV_surj t))).choose_spec x

@[simp]
lemma repr_bd (x : b.V t) : t (b.repr t x) = b.bd t x := by rw [← b.bd_mkV, b.mkV_repr]

def pull (f : M →ₗ[k] H) : SurfaceForm k M where
  prod := (b.prod.compl₂ f).comp f
  alt _ := b.alt _

@[simp]
lemma prod_pull (f : M →ₗ[k] H) (x y : M) :
    (b.pull f).prod x y = b.prod (f x) (f y) := rfl

/-- Induced form on absolute Alexander. -/
def fiber : SurfaceForm k (b.W t) := b.pull ((b.repr t).comp (b.W t).subtype)

lemma fiber_repr (x y : b.W t) :
    (b.fiber t).prod x y = b.prod (b.repr t x) (b.repr t y) := rfl

lemma repr_replace (x y : H) (h : t x = 0) :
    b.prod x (b.repr t (b.mkV t y)) = b.prod x y := by
  rw [← sub_eq_zero, ← map_sub]
  have : b.mkV t (b.repr t (b.mkV t y) - y) = 0 := by simp
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((b.mkV_eq_zero t).mp this)
  rw [←hc, map_smul]
  by_cases hg : b.Good
  · simp [h]
  · simp [sharp, hg]

@[simp]
lemma fiber_mkW (x y : LinearMap.ker t) :
    (b.fiber t).prod (b.mkW t x) (b.mkW t y) = b.prod x y := by
  rw [b.fiber_repr, b.mkW_val, b.mkW_val, b.repr_replace, b.skew, b.repr_replace, ← b.skew]
  · exact y.property
  · rw [b.repr_bd]; exact x.property

instance good_fiber [b.Good] : (b.fiber t).Good := by
  have := b.finite
  refine good_of_injective _ ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).mpr ?_)
  intro v
  obtain ⟨f, rfl⟩ := v.exists_extend
  let x := b.sharp (f.comp (b.mkV t))
  have hx : t x = 0 := by
    rw [← b.prod_sharp _ t, b.skew, b.prod_sharp]
    simp
  refine ⟨b.mkW t ⟨x, hx⟩, LinearMap.ext fun y => ?_⟩
  obtain ⟨z,rfl⟩ := b.mkW_surj t y
  rw [flat_apply, b.fiber_mkW, b.prod_sharp]
  rfl

lemma finrank_V [b.Good] (ht : t ≠ 0) :
    finrank k (b.V t) + 1 = finrank k H := by
  have := b.finite
  have e := (b.sheet t).finrank_quotient_add_finrank
  unfold sheet at e
  rw [finrank_span_singleton (show b.sharp t ≠ 0 from (map_ne_zero_iff _ b.sharp_injective).mpr ht)] at e
  exact e

lemma bd_surj (ht : t ≠ 0) : Function.Surjective (b.bd t) := by
  intro a
  obtain ⟨x,rfl⟩ := LinearMap.surjective_iff_ne_zero.mpr ht a
  exact ⟨b.mkV t x,rfl⟩

lemma finrank_W [b.Good] (ht : t ≠ 0) :
    finrank k (b.W t) + 2 = finrank k H := by
  have := b.finite
  have h := (b.bd t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (b.bd_surj t ht), finrank_top, finrank_self, add_comm] at h
  exact (congrArg (·+1) h).trans (b.finrank_V t ht)

/-! ## Scaling -/

variable {t} {u v : Dual k H} (e : k ∙ t = k ∙ u)

lemma mkV_sharp_scale (e : k ∙ t = k ∙ u) :
    b.mkV u (b.sharp t) = 0 := by
  obtain ⟨s,rfl⟩ := Submodule.span_singleton_eq_span_singleton.mp e.symm
  change b.mkV u (b.sharp ((s:k) • u)) = 0
  simp

def scaleV (e : k ∙ t = k ∙ u) : b.V t ≃ₗ[k] b.V u :=
  LinearEquiv.ofLinearMap
    (b.liftV _ _ (b.mkV_sharp_scale e))
    (b.liftV _ _ (b.mkV_sharp_scale e.symm))
    (LinearMap.ext fun x => by obtain ⟨_,rfl⟩ := b.mkV_surj _ x; rfl)
    (LinearMap.ext fun x => by obtain ⟨_,rfl⟩ := b.mkV_surj _ x; rfl)

@[simp] lemma scaleV_mkV (x : H) : b.scaleV e (b.mkV t x) = b.mkV u x := rfl

@[simp] lemma symm_scaleV : (b.scaleV e).symm = b.scaleV e.symm := rfl

lemma bd_scaleV {s : k} (h : s • t = u) (x : b.V t) :
    b.bd u (b.scaleV e x) = s * b.bd t x := by
  obtain ⟨_,rfl⟩ := b.mkV_surj t x
  subst u; rfl

def scaleW (e : k ∙ t = k ∙ u) : b.W t ≃ₗ[k] b.W u :=
  (b.scaleV e).ofSubmodules _ _ (by
    rw [Submodule.map_equiv_eq_comap_symm, symm_scaleV]
    ext x
    change b.bd t (b.scaleV e.symm x) = 0 ↔ b.bd u x = 0
    obtain ⟨s,hs⟩ := Submodule.span_singleton_eq_span_singleton.mp e.symm
    rw [bd_scaleV _ _ (show (s:k) • u = t from hs)]
    simp)

@[simp] lemma scaleW_val (x : b.W t) : (b.scaleW e x : b.V u) = b.scaleV e x := rfl

@[simp] lemma symm_scaleW : (b.scaleW e).symm = b.scaleW e.symm := by ext; rfl

@[simp] lemma scaleV_refl (x : b.V t) : b.scaleV rfl x = x := by
  obtain ⟨_,rfl⟩ := b.mkV_surj _ x; rfl

@[simp] lemma scaleV_scaleV (f : k ∙ u = k ∙ v) (x : b.V t) :
    b.scaleV f (b.scaleV e x) = b.scaleV (e.trans f) x := by
  obtain ⟨_,rfl⟩ := b.mkV_surj _ x; rfl

@[simp] lemma scaleW_refl (x : b.W t) : b.scaleW rfl x = x := Subtype.ext (b.scaleV_refl _)

@[simp] lemma scaleW_scaleW (f : k ∙ u = k ∙ v) (x : b.W t) :
    b.scaleW f (b.scaleW e x) = b.scaleW (e.trans f) x := Subtype.ext (b.scaleV_scaleV e f _)

lemma scaleW_mkW (x : LinearMap.ker t) :
    b.scaleW e (b.mkW t x) = b.mkW u ⟨x,by
      obtain ⟨s,rfl⟩ := Submodule.span_singleton_eq_span_singleton.mp e
      change (s:k) * t x = 0
      rw [show t x = 0 from x.property, mul_zero]⟩ := rfl

@[simp] lemma prod_scaleW (x y : b.W t) :
    (b.fiber u).prod (b.scaleW e x) (b.scaleW e y) = (b.fiber t).prod x y := by
  obtain ⟨_,rfl⟩ := b.mkW_surj _ x
  obtain ⟨_,rfl⟩ := b.mkW_surj _ y
  rw [scaleW_mkW, scaleW_mkW, fiber_mkW, fiber_mkW]

end SurfaceForm
end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
