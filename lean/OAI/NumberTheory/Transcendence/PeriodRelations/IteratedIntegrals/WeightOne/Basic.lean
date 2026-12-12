module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.SurfaceForm.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Polarizable weight-one Hodge structures

Internal interface used in the Alexander fiber arguments for paper 5.
We use the homological convention; the grading operator `anti`
is zero on the part pairing holomorphic periods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

open Module
open scoped Classical ComplexConjugate

structure WeightOne (H : Type*) [AddCommGroup H] [Module ℂ H] where
  sf : SurfaceForm ℂ H
  rat : Set H
  «conj» : H →ₗ⋆[ℂ] H
  anti : End ℂ H

namespace WeightOne
variable {H K : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
variable (a : WeightOne H)

class Good : Prop where
  sf_good : a.sf.Good
  zero_rat : 0 ∈ a.rat
  add_rat {x y} : x ∈ a.rat → y ∈ a.rat → x + y ∈ a.rat
  smul_rat (r : ℚ) {x} : x ∈ a.rat → (r:ℂ) • x ∈ a.rat
  span_rat : Submodule.span ℂ a.rat = ⊤
  prod_rat {x y} : x ∈ a.rat → y ∈ a.rat → ∃ r : ℚ, a.sf.prod x y = r
  conj_rat {x} : x ∈ a.rat → a.conj x = x
  anti_idem (x) : a.anti (a.anti x) = a.anti x
  anti_conj (x) : a.anti (a.conj x) = a.conj (x - a.anti x)
  prod_anti (x y) : a.sf.prod (a.anti x) y = a.sf.prod x (y - a.anti y)
  pos (x) : x ≠ 0 → a.anti x = x → 0 < (a.sf.prod (a.conj x) x).im

attribute [instance] Good.sf_good

/-- No nonzero rational in the kernel. -/
def General (t : Dual ℂ H) : Prop := ∀ x ∈ a.rat, t x = 0 → x = 0

/-- Holomorphic argument. -/
def Hol (t : Dual ℂ H) : Prop := ∀ x, t (a.anti x) = 0

def conjD : Dual ℂ H →ₗ⋆[ℂ] Dual ℂ H where
  toFun t := {
    toFun := fun x => conj (t (a.conj x))
    map_add' := by simp
    map_smul' := by simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

/-- Pure imaginary. -/
def Imag (t : Dual ℂ H) : Prop := a.conjD t = -t

@[simp]
lemma conjD_apply (t : Dual ℂ H) (x : H) :
    a.conjD t x = conj (t (a.conj x)) := rfl

section
variable [a.Good]

@[simp]
lemma conj_conj (x : H) : a.conj (a.conj x) = x := by
  have hx : x ∈ Submodule.span ℂ a.rat := Good.span_rat (a:=a) ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ h => rw [Good.conj_rat h, Good.conj_rat h]
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx, hy]
  | smul _ _ _ hx => simp [hx]

lemma prod_conj_conj (x y : H) :
    a.sf.prod (a.conj x) (a.conj y) = conj (a.sf.prod x y) := by
  have hx : x ∈ Submodule.span ℂ a.rat := Good.span_rat (a:=a) ▸ Submodule.mem_top
  have hy : y ∈ Submodule.span ℂ a.rat := Good.span_rat (a:=a) ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r,hr⟩ := Good.prod_rat hx hy
      rw [Good.conj_rat hx, Good.conj_rat hy, hr, map_ratCast]
    | zero => simp
    | add _ _ _ _ h g => simp [h, g]
    | smul _ _ _ hy => simp [hy]
  | zero => simp
  | add _ _ _ _ h g => simp [h, g]
  | smul _ _ _ hx => simp [hx]

@[simp]
lemma conjD_conjD (t) : a.conjD (a.conjD t) = t := by ext; simp

@[simp]
lemma sharp_conjD (t) : a.sf.sharp (a.conjD t) = a.conj (a.sf.sharp t) := by
  apply a.sf.ext
  intro z
  conv_rhs => enter [1]; rw [← a.conj_conj z]
  rw [a.prod_conj_conj]
  simp

lemma prod_anti (x y : H) : a.sf.prod (a.anti x) y = a.sf.prod x (y - a.anti y) :=
  Good.prod_anti x y

lemma anti_sharp (t : Dual ℂ H) (ht : a.Hol t) :
    a.anti (a.sf.sharp t) = a.sf.sharp t := by
  apply a.sf.ext
  intro z
  rw [a.sf.skew, a.prod_anti]
  simp [ht z]
end

end WeightOne

/-! ## Maps of fibers -/

namespace SurfaceForm

variable {H K : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
variable (b : SurfaceForm ℂ H) (b' : SurfaceForm ℂ K) (t : Dual ℂ H) (t' : Dual ℂ K)
variable {σ : ℂ →+* ℂ} (f : H →ₛₗ[σ] K)

/-- Induced map on relative Alexander fibers (junk unless maps sheet to sheet). -/
def mapV : b.V t →ₛₗ[σ] b'.V t' :=
  ((b'.mkV t').comp f).comp (b.repr t)

lemma mapV_mkV (h : f (b.sharp t) ∈ ℂ ∙ b'.sharp t') (x : H) :
    b.mapV b' t t' f (b.mkV t x) = b'.mkV t' (f x) := by
  have : b.mkV t (b.repr t (b.mkV t x) - x) = 0 := by simp
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((b.mkV_eq_zero t).mp this)
  rw [mapV, LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, ← map_sub,
    ← hc, map_smulₛₗ, map_smul, (b'.mkV_eq_zero t').mpr h, smul_zero]

lemma mapV_mem (h : ∀ x, t x = 0 → t' (f x) = 0) (v : b.V t) (hv : v ∈ b.W t) :
    b.mapV b' t t' f v ∈ b'.W t' :=
  h _ ((b.repr_bd t v).trans hv)

/-- Induced map on absolute Alexander fibers (junk unless maps sheet to sheet,
kernel to kernel). -/
def mapW : b.W t →ₛₗ[σ] b'.W t' :=
  if h : ∀ x, t x = 0 → t' (f x) = 0 then
    (b.mapV b' t t' f).restrict (mapV_mem b b' t t' f h)
  else 0

lemma coe_mapW (h : ∀ x, t x = 0 → t' (f x) = 0) (x : b.W t) :
    (b.mapW b' t t' f x : b'.V t') = b.mapV b' t t' f x := by
  rw [mapW, dite_eq_left h]
  rfl

lemma mapW_mkW (h : ∀ x, t x = 0 → t' (f x) = 0)
    (hs : f (b.sharp t) ∈ ℂ ∙ b'.sharp t') (x : LinearMap.ker t) :
    b.mapW b' t t' f (b.mkW t x) = b'.mkW t' ⟨f x, h _ x.property⟩ :=
  Subtype.ext ((b.coe_mapW b' t t' f h _).trans (b.mapV_mkV b' t t' f hs _))

end SurfaceForm

namespace WeightOne

variable {H : Type*} [AddCommGroup H] [Module ℂ H]
variable (a : WeightOne H)

/-- Anti projection at holomorphic argument. -/
def antiV (t : Dual ℂ H) : End ℂ (a.sf.V t) := a.sf.mapV a.sf t t a.anti

/-- Anti projection at holomorphic argument. -/
def antiW (t : Dual ℂ H) : End ℂ (a.sf.W t) := a.sf.mapW a.sf t t a.anti

/-- Conjugation at pure imaginary argument. -/
def imagW (t : Dual ℂ H) : a.sf.W t →ₗ⋆[ℂ] a.sf.W t :=
  a.sf.mapW a.sf t t a.conj

variable {a} {t : Dual ℂ H}

lemma coe_antiW (ht : a.Hol t) (x : a.sf.W t) :
    (a.antiW t x : a.sf.V t) = a.antiV t x :=
  a.sf.coe_mapW a.sf t t a.anti (fun _ _ => ht _) x

variable [a.Good]

lemma antiV_mkV (ht : a.Hol t) (x : H) :
    a.antiV t (a.sf.mkV t x) = a.sf.mkV t (a.anti x) := by
  apply SurfaceForm.mapV_mkV
  rw [a.anti_sharp t ht]
  exact Submodule.mem_span_singleton_self _

lemma antiW_mkW (ht : a.Hol t) (x : LinearMap.ker t) :
    a.antiW t (a.sf.mkW t x) = a.sf.mkW t ⟨a.anti x, ht _⟩ :=
  Subtype.ext ((coe_antiW ht _).trans (antiV_mkV ht _))

lemma antiV_idem (ht : a.Hol t) (x : a.sf.V t) :
    a.antiV t (a.antiV t x) = a.antiV t x := by
  obtain ⟨_,rfl⟩ := a.sf.mkV_surj t x
  rw [antiV_mkV ht, antiV_mkV ht, Good.anti_idem]

lemma antiW_idem (ht : a.Hol t) (x : a.sf.W t) :
    a.antiW t (a.antiW t x) = a.antiW t x := by
  apply Subtype.ext
  rw [coe_antiW ht, coe_antiW ht, antiV_idem ht]

omit [a.Good] in
lemma Imag.conj_ker (ht : a.Imag t) (x) (hx : t x = 0) :
    t (a.conj x) = 0 := by
  have : conj (t (a.conj x)) = 0 := by
    rw [← a.conjD_apply, ht, LinearMap.neg_apply, hx, neg_zero]
  simpa using this

lemma imagW_mkW (ht : a.Imag t) (x : LinearMap.ker t) :
    a.imagW t (a.sf.mkW t x) = a.sf.mkW t ⟨a.conj x, ht.conj_ker _ x.property⟩ := by
  apply SurfaceForm.mapW_mkW _ _ _ _ _ ht.conj_ker
  rw [← a.sharp_conjD, ht, map_neg]
  exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

lemma imagW_involutive (ht : a.Imag t) (x : a.sf.W t) :
    a.imagW t (a.imagW t x) = x := by
  obtain ⟨_,rfl⟩ := a.sf.mkW_surj t x
  rw [imagW_mkW ht, imagW_mkW ht]
  congr 1
  exact Subtype.ext (a.conj_conj _)

end WeightOne

/-- Injection with polarized adjoint. Think of `embed` as transfer and `back` as push on
homology. -/
structure WMap {H K : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
    (a : WeightOne H) (b : WeightOne K) where
  embed : H →ₗ[ℂ] K
  back : K →ₗ[ℂ] H
  back_rat : Set.MapsTo back b.rat a.rat
  back_anti (y) : back (b.anti y) = a.anti (back y)
  adjoint (y x) : b.sf.prod y (embed x) = a.sf.prod (back y) x
  factor : ℂ
  factor_pos : 0 < factor.re
  factor_real : factor.im = 0
  back_embed (x) : back (embed x) = factor • x

namespace WMap

variable {H K : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
variable {a : WeightOne H} {b : WeightOne K}
variable (F : WMap a b)

lemma factor_ne : F.factor ≠ 0 := by
  intro h
  have := F.factor_pos
  rw [h, Complex.zero_re] at this
  exact (lt_irrefl _) this

lemma embed_injective : Function.Injective F.embed := by
  intro x y h
  have := congrArg F.back h
  rw [back_embed, back_embed] at this
  exact smul_right_injective _ F.factor_ne this

lemma back_surj : Function.Surjective F.back := fun x => ⟨F.embed (F.factor⁻¹ • x), by
  rw [back_embed, smul_inv_smul₀ F.factor_ne]⟩

/-- Pullback on covectors. -/
def push : Dual ℂ H →ₗ[ℂ] Dual ℂ K := F.back.dualMap

@[simp] lemma push_apply (t : Dual ℂ H) (y) : F.push t y = t (F.back y) := rfl

lemma push_injective : Function.Injective F.push := by
  intro t u h
  ext x
  obtain ⟨y,rfl⟩ := F.back_surj x
  exact DFunLike.congr_fun h y

lemma hol_push {t} (ht : a.Hol t) : b.Hol (F.push t) := fun y => by
  rw [push_apply, back_anti]; exact ht _

variable (t : Dual ℂ H)

/-- Fiberwise embedding. -/
def fiber : a.sf.W t →ₗ[ℂ] b.sf.W (F.push t) :=
  a.sf.mapW b.sf t (F.push t) F.embed

def backFiber : b.sf.W (F.push t) →ₗ[ℂ] a.sf.W t :=
  b.sf.mapW a.sf (F.push t) t F.back

lemma embed_ker (x : H) (hx : t x = 0) : F.push t (F.embed x) = 0 := by
  rw [push_apply, back_embed, map_smul, hx, smul_zero]

lemma prod_embed (x y : H) :
    b.sf.prod (F.embed x) (F.embed y) = F.factor * a.sf.prod x y := by
  rw [adjoint, back_embed, map_smul, LinearMap.smul_apply, smul_eq_mul]

variable [a.Good] [b.Good]

@[simp] lemma sharp_push : b.sf.sharp (F.push t) = F.embed (a.sf.sharp t) := by
  apply b.sf.ext; intro z
  rw [adjoint, SurfaceForm.prod_sharp, SurfaceForm.prod_sharp, push_apply]

lemma fiber_mkW (x : LinearMap.ker t) :
    F.fiber t (a.sf.mkW t x) = b.sf.mkW (F.push t) ⟨F.embed x,F.embed_ker t _ x.property⟩ := by
  apply SurfaceForm.mapW_mkW _ _ _ _ _ (F.embed_ker t)
  rw [← sharp_push]
  exact Submodule.mem_span_singleton_self _

lemma backFiber_mkW (x : LinearMap.ker (F.push t)) :
    F.backFiber t (b.sf.mkW (F.push t) x) = a.sf.mkW t ⟨F.back x,x.property⟩ := by
  apply SurfaceForm.mapW_mkW _ _ _ _ _ (fun _ h => h)
  rw [sharp_push, back_embed]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

lemma fiber_adj (y x) :
    (b.sf.fiber (F.push t)).prod y (F.fiber t x) =
      (a.sf.fiber t).prod (F.backFiber t y) x := by
  obtain ⟨_,rfl⟩ := a.sf.mkW_surj t x
  obtain ⟨_,rfl⟩ := b.sf.mkW_surj _ y
  rw [fiber_mkW, backFiber_mkW, SurfaceForm.fiber_mkW, SurfaceForm.fiber_mkW]
  exact F.adjoint _ _

lemma backFiber_fiber (x) :
    F.backFiber t (F.fiber t x) = F.factor • x := by
  obtain ⟨_,rfl⟩ := a.sf.mkW_surj t x
  rw [fiber_mkW, backFiber_mkW, ← map_smul]
  exact congrArg _ (Subtype.ext (F.back_embed _))

lemma embed_anti (x : H) : F.embed (a.anti x) = b.anti (F.embed x) := by
  apply b.sf.ext
  intro z
  rw [F.adjoint, b.sf.skew z, a.sf.skew, a.prod_anti, b.prod_anti, b.sf.skew, F.adjoint]
  rw [map_sub F.back, back_anti, a.sf.skew]

lemma back_conj (y : K) : F.back (b.conj y) = a.conj (F.back y) := by
  have hy : y ∈ Submodule.span ℂ b.rat := WeightOne.Good.span_rat (a:=b) ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem _ h =>
    rw [WeightOne.Good.conj_rat h, WeightOne.Good.conj_rat (F.back_rat h)]
  | zero => simp
  | add _ _ _ _ h g => simp [h, g]
  | smul _ _ _ h => simp [h]

lemma embed_conj (x : H) : F.embed (a.conj x) = b.conj (F.embed x) := by
  apply b.sf.ext
  intro z
  rw [← b.conj_conj z, b.prod_conj_conj, F.adjoint, F.adjoint,
    F.back_conj, F.back_conj, a.prod_conj_conj]

end WMap
end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
