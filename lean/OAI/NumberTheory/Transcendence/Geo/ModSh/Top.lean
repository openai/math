module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sections
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Local
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Modules on ordinary ringed spaces

Here `M : ModSh R`, `R : RingSh (TopSite X)` where `X` is a space.
For `s : M.Raw` (an arbitrary assignment of a stalk element to each point),
we have

* `M.RegAt x s`, regularity at a point
* `M.RegOn W s`, regularity on **a neighborhood** of a set
* `M.HomRegOn N W f`, a stalkwise linear map sends regular germs to
  regular germs at each point of `W`. Beware: this is a pointwise condition;
  e.g. even for a singleton it does *not* transport to a neighborhood
  in general. Typically take `W` open.
* `ModSh.GermData` for constructing sheaves from a regularity predicate.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {x : X} {U V : Opens X} {W : Set X}

namespace Sheets

variable {A : X → Type*} {B : X → Type*}
variable {a : TopSheets A} {b : TopSheets B} {s t : ∀ x, A x}

section

variable [∀ x, SMul (A x) (B x)] [hs : a.HasSMul b] {m : ∀ x, B x}

lemma RegAt.smul (h : a.RegAt x s) (h' : b.RegAt x m) : b.RegAt x (s • m) :=
  hs.smul.regAt h h'

lemma RegOn.smul (h : a.RegOn W s) (h' : b.RegOn W m) : b.RegOn W (s • m) :=
  hs.smul.regOn h h'

end

section

variable [∀ x, One (A x)] [∀ x, Mul (A x)]

lemma regAt_one (a : TopSheets A) [a.HasMul] (x : X) : a.RegAt x 1 :=
  a.global_one.regAt x

lemma regOn_one (a : TopSheets A) [a.HasMul] (W : Set X) : a.RegOn W 1 :=
  a.global_one.regOn W

variable [hm : a.HasMul]

lemma RegAt.mul (h : a.RegAt x s) (h' : a.RegAt x t) : a.RegAt x (s * t) :=
  hm.mul.regAt h h'

lemma RegOn.mul (h : a.RegOn W s) (h' : a.RegOn W t) : a.RegOn W (s * t) :=
  hm.mul.regOn h h'

end

section

variable [∀ x, CommRing (A x)]

def regAtSubring (a : TopSheets A) [a.Additive] [a.HasMul] (x : X) :
    Subring (∀ x, A x) where
  __ := a.regAtAddSubgroup x
  mul_mem' := RegAt.mul
  one_mem' := a.regAt_one x

def regOnSubring (a : TopSheets A) [a.Additive] [a.HasMul] (W : Set X) :
    Subring (∀ x, A x) where
  __ := a.regOnAddSubgroup W
  mul_mem' := RegOn.mul
  one_mem' := a.regOn_one W

variable [a.Additive] [a.HasMul]

lemma RegAt.pow (h : a.RegAt x s) (n : ℕ) : a.RegAt x (s ^ n) :=
  (a.regAtSubring x).pow_mem h n

lemma RegOn.pow (h : a.RegOn W s) (n : ℕ) : a.RegOn W (s ^ n) :=
  (a.regOnSubring W).pow_mem h n

end

section

variable [∀ x, CommRing (A x)] [a.HasMul]

lemma RegAt.exists_inv (h : a.RegAt x s) (hu : IsUnit (s x)) :
    ∃ t, a.RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨b, e⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨t, ht, rfl⟩ := a.exists_regAt b
  exact ⟨t, ht, (h.mul ht).eventuallyEq (a.regAt_one x) e⟩

lemma RegAt.eventually_isUnit (h : a.RegAt x s) (hu : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) := by
  obtain ⟨_, _, e⟩ := h.exists_inv hu
  exact e.mono fun _ h' ↦ isUnit_iff_exists_inv.mpr ⟨_, h'⟩

lemma RegAt.of_smul [∀ x, AddCommGroup (B x)] [∀ x, Module (A x) (B x)]
    [a.HasSMul b] {m : ∀ x, B x} (hm : b.RegAt x (s • m)) (h : a.RegAt x s)
    (hu : IsUnit (s x)) : b.RegAt x m := by
  obtain ⟨t, ht, e⟩ := h.exists_inv hu
  refine (ht.smul hm).congr (e.mono fun y hy ↦ ?_)
  change t y • s y • m y = _
  rw [← mul_smul, mul_comm, hy, one_smul]

lemma RegAt.units_inv {u : (∀ x, A x)ˣ} (h : a.RegAt x u) : a.RegAt x ↑(u⁻¹) := by
  refine RegAt.of_smul ?_ h (u.isUnit.map (Pi.evalRingHom A x))
  rw [smul_eq_mul, Units.mul_inv]
  exact a.regAt_one x

lemma RegOn.units_inv {u : (∀ x, A x)ˣ} (h : a.RegOn W u) : a.RegOn W ↑(u⁻¹) :=
  fun _ hy ↦ (h hy).units_inv

end

lemma RegOn.sec_apply (h : a.RegOn U s) (x : X) (hx) :
    h.sec x hx = s x := rfl

/-- Reflection of regularity by an injective family of maps. -/
lemma regAt_reflect [∀ x, Nonempty (A x)] {f : ∀ x, A x → B x}
    (hf : ∀ ⦃t⦄, a.RegAt x t → b.RegAt x (fun y ↦ f y (t y)))
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (f y))
    (hs : b.RegAt x (fun y ↦ f y (s y))) :
    a.RegAt x s := by
  obtain ⟨t, ht, e⟩ := a.exists_regAt (s x)
  apply ht.congr
  filter_upwards [hi, (hf ht).eventuallyEq hs (congrArg _ e)] with y h h' using h h'

lemma good_of_regAt [∀ x, Nonempty (A x)] {f : ∀ x, A x → B x}
    (hf : ∀ x ∈ U, ∀ ⦃t⦄, a.RegAt x t → b.RegAt x (fun y ↦ f y (t y)))
    {r : (TopSite X).Fam A U} (hr : a.Good r) :
    b.Good (fun y h ↦ f y (r y h)) := by
  obtain ⟨t, ht, e⟩ := hr.exists_extend
  have h : b.RegOn U (fun y ↦ f y (t y)) := fun y hy ↦ hf y hy (ht hy)
  exact h.good.congr (fun y hy ↦ congrArg (f y) (e y hy))

end Sheets

variable {R : RingSh (TopSite X)}

namespace RingSh

variable (M : RingSh (TopSite X))

abbrev RegAt (x : X) (s : M.Raw) : Prop := M.sheets.RegAt x s

abbrev RegOn (W : Set X) (s : M.Raw) : Prop := M.sheets.RegOn W s

lemma exists_regAt (v : M x) : ∃ s, M.RegAt x s ∧ s x = v :=
  M.sheets.exists_regAt v

lemma regAt_zero (x : X) : M.RegAt x 0 := M.sheets.regAt_zero x
lemma regOn_zero (W : Set X) : M.RegOn W 0 := M.sheets.regOn_zero W
lemma regAt_one (x : X) : M.RegAt x 1 := M.sheets.regAt_one x
lemma regOn_one (W : Set X) : M.RegOn W 1 := M.sheets.regOn_one W

lemma regAt_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegAt x (s i)) :
    M.RegAt x (∑ i ∈ I, s i) :=
  Sheets.regAt_sum h

lemma regOn_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegOn W (s i)) :
    M.RegOn W (∑ i ∈ I, s i) :=
  Sheets.regOn_sum h

variable {M} {N : RingSh (TopSite X)} {s : M.Raw}

lemma Hom.regAt (f : M.Hom N) (h : M.RegAt x s) : N.RegAt x (f.rawMap s) :=
  f.good.regAt h

lemma Hom.regOn (f : M.Hom N) (h : M.RegOn W s) : N.RegOn W (f.rawMap s) :=
  f.good.regOn h

end RingSh

namespace ModSh

variable (M : ModSh R)

abbrev RegAt (x : X) (s : M.Raw) : Prop := M.sheets.RegAt x s

abbrev RegOn (W : Set X) (s : M.Raw) : Prop := M.sheets.RegOn W s

lemma exists_regAt (v : M x) : ∃ s, M.RegAt x s ∧ s x = v :=
  M.sheets.exists_regAt v

lemma regAt_zero (x : X) : M.RegAt x 0 := M.sheets.regAt_zero x
lemma regOn_zero (W : Set X) : M.RegOn W 0 := M.sheets.regOn_zero W

lemma regAt_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegAt x (s i)) :
    M.RegAt x (∑ i ∈ I, s i) :=
  Sheets.regAt_sum h

lemma regOn_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegOn W (s i)) :
    M.RegOn W (∑ i ∈ I, s i) :=
  Sheets.regOn_sum h

variable {M} {N : ModSh R} {s : M.Raw}

lemma Hom.regAt (f : M.Hom N) (h : M.RegAt x s) : N.RegAt x (f.rawMap s) :=
  f.good.regAt h

lemma Hom.regOn (f : M.Hom N) (h : M.RegOn W s) : N.RegOn W (f.rawMap s) :=
  f.good.regOn h

end ModSh

namespace ModSh

/-- Preservation of regularity on a set. Typically take `W` open; see caveat above. -/
def HomRegOn (M : ModSh R) (N : ModSh R) (W : Set X)
    (f : ∀ x, M x →ₗ[R x] N x) : Prop :=
  ∀ ⦃x⦄, x ∈ W → ∀ ⦃s⦄, M.RegAt x s → N.RegAt x (fun y ↦ f y (s y))

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {f g : ∀ x, M x →ₗ[R x] N x} {s : M.Raw}

lemma Hom.homRegOn (f : M.Hom N) (W : Set X) : M.HomRegOn N W f :=
  fun _ _ _ h ↦ f.regAt h

lemma homRegOn_id (M : ModSh R) (W : Set X) :
    M.HomRegOn M W (fun _ ↦ .id) :=
  (Hom.id M).homRegOn W

lemma homRegOn_zero (M : ModSh R) (N : ModSh R) (W : Set X) :
    M.HomRegOn N W 0 :=
  (0 : M.Hom N).homRegOn W

namespace HomRegOn

variable (hf : M.HomRegOn N W f)
include hf

lemma regOn (hs : M.RegOn W s) : N.RegOn W (fun y ↦ f y (s y)) :=
  fun _ hy ↦ hf hy (hs hy)

lemma mono {W' : Set X} (h : W' ⊆ W) : M.HomRegOn N W' f :=
  fun _ hx _ h' ↦ hf (h hx) h'

lemma add (hg : M.HomRegOn N W g) : M.HomRegOn N W (f + g) :=
  fun _ hx _ h ↦ (hf hx h).add (hg hx h)

lemma neg : M.HomRegOn N W (-f) :=
  fun _ hx _ h ↦ (hf hx h).neg

lemma sub (hg : M.HomRegOn N W g) : M.HomRegOn N W (f - g) :=
  fun _ hx _ h ↦ (hf hx h).sub (hg hx h)

lemma smul {a : R.Raw} (ha : R.RegOn W a) : M.HomRegOn N W (a • f) :=
  fun _ hx _ h ↦ (ha hx).smul (hf hx h)

lemma comp {g : ∀ x, P x →ₗ[R x] M x} (hg : P.HomRegOn M W g) :
    P.HomRegOn N W (fun x ↦ (f x).comp (g x)) :=
  fun _ hx _ h ↦ hf hx (hg hx h)

lemma congr (h : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, f y = g y) : M.HomRegOn N W g := by
  intro x hx s hs
  exact (hf hx hs).congr ((h x hx).mono fun y e ↦ DFunLike.congr_fun e (s y))

lemma congr_of_isOpen (ho : IsOpen W) (h : ∀ y ∈ W, f y = g y) : M.HomRegOn N W g :=
  hf.congr fun _ hx ↦ mem_of_superset (ho.mem_nhds hx) (fun _ hy ↦ h _ hy)

lemma reflect (hx : x ∈ W) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (f y))
    (h : N.RegAt x (fun y ↦ f y (s y))) : M.RegAt x s :=
  Sheets.regAt_reflect (hf hx) hi h

omit hf

lemma symm {e : ∀ x, M x ≃ₗ[R x] N x}
    (h : M.HomRegOn N W (fun x ↦ (e x).toLinearMap)) :
    N.HomRegOn M W (fun x ↦ (e x).symm.toLinearMap) :=
  fun _ hx _ hs ↦ h.reflect hx (Eventually.of_forall fun y ↦ (e y).injective)
    (hs.congr (Eventually.of_forall fun y ↦ ((e y).apply_symm_apply _).symm))

lemma good (h : M.HomRegOn N U f) {s : M.Fam U} (hs : M.Good s) :
    N.Good (fun y hy ↦ f y (s y hy)) :=
  Sheets.good_of_regAt (f := fun x ↦ f x) (fun _ hx _ ht ↦ h hx ht) hs

/-- Induced map on sections. -/
def sec (h : M.HomRegOn N U f) : M.Sec U →ₗ[R.Sec U] N.Sec U where
  toFun s := N.sheets.mkSec _ (h.good s.good)
  map_add' s t := by ext; exact map_add (f _) _ _
  map_smul' _ _ := by ext; exact map_smul (f _) _ _

@[simp]
lemma sec_apply (h : M.HomRegOn N U f) (s : M.Sec U) (x : X) (hx) :
    h.sec s x hx = f x (s x hx) := rfl

def hom (h : M.HomRegOn N Set.univ f) : M.Hom N :=
  ⟨f, Sheets.map_of_regAt fun _ _ ht ↦ h (Set.mem_univ _) ht⟩

@[simp] lemma hom_stalk (h : M.HomRegOn N Set.univ f) : h.hom.stalk = f := rfl

end HomRegOn
end ModSh

structure RingSh.GermData (A : X → Type*) [∀ x, CommRing (A x)] extends SheetGerms A where
  zero {p} : RegAt p 0
  add {p s t} : RegAt p s → RegAt p t → RegAt p (s + t)
  neg {p s} : RegAt p s → RegAt p (-s)
  one {p} : RegAt p 1
  mul {p s t} : RegAt p s → RegAt p t → RegAt p (s * t)

structure ModSh.GermData (R : RingSh (TopSite X)) (A : X → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module (R x) (A x)]
    extends SheetGerms A where
  zero {p} : RegAt p 0
  add {p s t} : RegAt p s → RegAt p t → RegAt p (s + t)
  neg {p s} : RegAt p s → RegAt p (-s)
  smul {p a s} : R.RegAt p a → RegAt p s → RegAt p (a • s)

variable {A : X → Type*}

lemma SheetGerms.additive_mk [∀ x, AddCommGroup (A x)] (d : SheetGerms A)
    (zero : ∀ x, d.RegAt x 0)
    (add : ∀ x s t, d.RegAt x s → d.RegAt x t → d.RegAt x (s+t))
    (neg : ∀ x s, d.RegAt x s → d.RegAt x (-s)) :
    d.sheets.Additive where
  zero := Sheets.global_of_regAt fun x ↦ d.regAt_sheets.mpr (zero x)
  add := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (add _ _ _ (d.regAt_sheets.mp h) (d.regAt_sheets.mp h'))
  neg := Sheets.map_of_regAt fun _ _ h ↦ d.regAt_sheets.mpr (neg _ _ (d.regAt_sheets.mp h))

namespace RingSh.GermData

variable [∀ x, CommRing (A x)] (d : RingSh.GermData A)

lemma additive : d.sheets.Additive :=
  d.additive_mk (fun _ ↦ d.zero) (fun _ _ _ ↦ d.add) (fun _ _ ↦ d.neg)

lemma hasMul : d.sheets.HasMul where
  one := Sheets.global_of_regAt fun _ ↦ d.regAt_sheets.mpr d.one
  mul := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (d.mul (d.regAt_sheets.mp h) (d.regAt_sheets.mp h'))

@[implicit_reducible]
def ringSh : RingSh (TopSite X) where
  stalk := A
  sheets := d.sheets
  good_zero := d.additive.zero _
  good_add := fun h h' ↦ d.additive.add h h'
  good_neg := fun h ↦ d.additive.neg h
  good_one := d.hasMul.one _
  good_mul := fun h h' ↦ d.hasMul.mul h h'

@[simp] lemma regAt_ringSh {s : ∀ x, A x} : d.ringSh.RegAt x s ↔ d.RegAt x s :=
  d.regAt_sheets

end RingSh.GermData

namespace ModSh.GermData

variable [∀ x, AddCommGroup (A x)] [∀ x, Module (R x) (A x)]
  (d : ModSh.GermData R A)

lemma additive : d.sheets.Additive :=
  d.additive_mk (fun _ ↦ d.zero) (fun _ _ _ ↦ d.add) (fun _ _ ↦ d.neg)

lemma hasSMul : R.sheets.HasSMul d.sheets where
  smul := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (d.smul h (d.regAt_sheets.mp h'))

@[implicit_reducible]
def modSh : ModSh R where
  stalk := A
  sheets := d.sheets
  good_zero := d.additive.zero _
  good_add := fun h h' ↦ d.additive.add h h'
  good_neg := fun h ↦ d.additive.neg h
  good_smul := fun h h' ↦ d.hasSMul.smul h h'

@[simp] lemma regAt_modSh {s : ∀ x, A x} : d.modSh.RegAt x s ↔ d.RegAt x s :=
  d.regAt_sheets

end ModSh.GermData

end OAI.NumberTheory.Transcendence
