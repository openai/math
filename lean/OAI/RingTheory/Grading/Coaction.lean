module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Algebra.Basic

/-!
# Explicit gradings

`G : Grading Γ A` grades the commutative ring `A` by an additive commutative monoid `Γ`.
It is explicit data (several gradings or actions can be used on a single ring).

* `G.coaction : A →+* AddMonoidAlgebra A Γ`, the character action
* `G.proj d : A →+ A` the degree-`d` projection
* `G.HasDegree d x`, homogeneous of degree `d`
* `G.IsHomogeneous x`, homogeneous
* `G.degreeSupport x`, degrees occurring
* `G.induction`, additive induction using `HasDegree`
* `G.DegreeZeroScalars k`, class saying `k` maps to degree zero
* `G.Respects H f`, map preserving degree

The coaction comes with an induction principle expressing that homogeneous elements
span the ring additively. This permits direct calculations in the ring and leaves the
choice of base field open.
-/

@[expose] public noncomputable section

namespace OAI.RingTheory

open AddMonoidAlgebra

/-- A grading on `A` by `Γ`, expressed via a toric coaction. -/
structure Grading (Γ A : Type*) [AddCommMonoid Γ] [CommRing A] where
  /-- The coaction; its coefficients are the homogeneous components. -/
  coaction : A →+* AddMonoidAlgebra A Γ
  /-- Homogeneous elements generate the underlying additive monoid. -/
  homogeneous_induction : ∀ P : A → Prop,
    (∀ d x, coaction x = single d x → P x) →
    (∀ x y, P x → P y → P (x + y)) → ∀ x, P x

namespace Grading

variable {Γ A B : Type*} [AddCommMonoid Γ] [CommRing A] [CommRing B]
  (G : Grading Γ A) (H : Grading Γ B)
  {d e : Γ} {x y : A}

/-- Homogeneous of degree `d`. Zero has every degree. -/
structure HasDegree (d : Γ) (x : A) : Prop where
  coaction : G.coaction x = single d x

/-- Homogeneous of some degree. -/
def IsHomogeneous (x : A) : Prop := ∃ d, G.HasDegree d x

/-- The homogeneous projection. -/
@[no_expose]
def proj (d : Γ) : A →+ A where
  toFun x := (G.coaction x).coeff d
  map_zero' := by simp
  map_add' _ _ := by simp

/-- The degrees occurring with nonzero projection. -/
@[no_expose]
def degreeSupport (x : A) : Finset Γ := (G.coaction x).coeff.support

theorem hasDegree_iff_coaction : G.HasDegree d x ↔ G.coaction x = single d x :=
  ⟨HasDegree.coaction, fun h => ⟨h⟩⟩

@[simp] theorem coeff_coaction (x : A) (d : Γ) :
    (G.coaction x).coeff d = G.proj d x := by rfl

@[simp] theorem support_coaction (x : A) : (G.coaction x).coeff.support = G.degreeSupport x := by rfl

@[simp] theorem mem_degreeSupport : d ∈ G.degreeSupport x ↔ G.proj d x ≠ 0 :=
  Finsupp.mem_support_iff

/-- Additive induction on elements by homogeneous generators. -/
@[elab_as_elim]
theorem induction {motive : A → Prop} (x : A)
    (deg : ∀ d x, G.HasDegree d x → motive x)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  G.homogeneous_induction motive (fun d x h => deg d x ⟨h⟩) add x

@[simp] theorem hasDegree_zero (d : Γ) : G.HasDegree d 0 := ⟨by simp⟩
@[simp] theorem hasDegree_one : G.HasDegree 0 1 := ⟨by rw [map_one, one_def]⟩

@[simp] theorem hasDegree_natCast (n : ℕ) : G.HasDegree 0 n :=
  ⟨by rw [map_natCast, natCast_def]⟩

@[simp] theorem hasDegree_ofNat (n : ℕ) [n.AtLeastTwo] : G.HasDegree 0 ofNat(n) := G.hasDegree_natCast n

@[simp] theorem hasDegree_intCast (n : ℤ) : G.HasDegree 0 n :=
  ⟨by rw [map_intCast, intCast_def]⟩

section
variable {G}

theorem HasDegree.isHomogeneous (h : G.HasDegree d x) : G.IsHomogeneous x := ⟨d, h⟩

theorem HasDegree.unique (h : G.HasDegree d x) (h' : G.HasDegree e x) (hne : x ≠ 0) : d = e :=
  (single_left_inj hne).mp (h.coaction.symm.trans h'.coaction)

theorem HasDegree.proj (h : G.HasDegree d x) [Decidable (d = e)] :
    G.proj e x = if d = e then x else 0 := by
  rw [← coeff_coaction, h.coaction, coeff_single, Finsupp.single_apply]

theorem HasDegree.proj_eq (h : G.HasDegree d x) : G.proj d x = x := by
  classical rw [h.proj, ite_eq_left rfl]

theorem HasDegree.proj_eq_zero (h : G.HasDegree d x) (hne : d ≠ e) : G.proj e x = 0 := by
  classical rw [h.proj, ite_eq_right hne]

theorem HasDegree.add (hx : G.HasDegree d x) (hy : G.HasDegree d y) : G.HasDegree d (x + y) :=
  ⟨by rw [map_add, hx.coaction, hy.coaction, single_add]⟩

theorem HasDegree.neg (hx : G.HasDegree d x) : G.HasDegree d (-x) :=
  ⟨by rw [map_neg, hx.coaction, single_neg]⟩

theorem HasDegree.sub (hx : G.HasDegree d x) (hy : G.HasDegree d y) : G.HasDegree d (x - y) :=
  ⟨by rw [map_sub, hx.coaction, hy.coaction, single_sub]⟩

theorem HasDegree.mul (hx : G.HasDegree d x) (hy : G.HasDegree e y) : G.HasDegree (d + e) (x * y) :=
  ⟨by rw [map_mul, hx.coaction, hy.coaction, single_mul_single]⟩

theorem HasDegree.pow (hx : G.HasDegree d x) (n : ℕ) : G.HasDegree (n • d) (x ^ n) :=
  ⟨by rw [map_pow, hx.coaction, single_pow]⟩

end

/-- The degree-`d` piece. -/
def homogeneousSubgroup (d : Γ) : AddSubgroup A where
  carrier := {x | G.HasDegree d x}
  add_mem' := HasDegree.add
  zero_mem' := G.hasDegree_zero d
  neg_mem' := HasDegree.neg

@[simp] theorem mem_homogeneousSubgroup : x ∈ G.homogeneousSubgroup d ↔ G.HasDegree d x := Iff.rfl

@[simp] theorem hasDegree_neg : G.HasDegree d (-x) ↔ G.HasDegree d x :=
  ⟨fun h => neg_neg x ▸ h.neg, HasDegree.neg⟩

theorem hasDegree_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, G.HasDegree d (f i)) : G.HasDegree d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (G.HasDegree d) (fun _ _ => HasDegree.add) (G.hasDegree_zero d) h

theorem hasDegree_prod {ι : Type*} {s : Finset ι} {w : ι → Γ} {f : ι → A}
    (h : ∀ i ∈ s, G.HasDegree (w i) (f i)) : G.HasDegree (∑ i ∈ s, w i) (∏ i ∈ s, f i) :=
  ⟨by
    rw [map_prod, ← prod_single]
    exact Finset.prod_congr rfl fun i hi => (h i hi).coaction⟩

@[simp] theorem isHomogeneous_zero : G.IsHomogeneous 0 := (G.hasDegree_zero 0).isHomogeneous
@[simp] theorem isHomogeneous_one : G.IsHomogeneous 1 := G.hasDegree_one.isHomogeneous

section
variable {G}

theorem IsHomogeneous.mul (hx : G.IsHomogeneous x) (hy : G.IsHomogeneous y) : G.IsHomogeneous (x * y) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact (hx.mul hy).isHomogeneous

theorem IsHomogeneous.pow (hx : G.IsHomogeneous x) (n : ℕ) : G.IsHomogeneous (x ^ n) := by
  obtain ⟨_, hx⟩ := hx
  exact (hx.pow n).isHomogeneous

end

@[simp] theorem isHomogeneous_neg : G.IsHomogeneous (-x) ↔ G.IsHomogeneous x := by
  simp [IsHomogeneous]

theorem isHomogeneous_prod {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, G.IsHomogeneous (f i)) : G.IsHomogeneous (∏ i ∈ s, f i) :=
  Finset.prod_induction f G.IsHomogeneous (fun _ _ => IsHomogeneous.mul) G.isHomogeneous_one h

/-! ## Projection decomposition -/

@[simp] theorem hasDegree_proj (d : Γ) (x : A) : G.HasDegree d (G.proj d x) := by
  induction x using G.induction with
  | deg e x hx =>
    obtain rfl | h := eq_or_ne e d
    · rwa [hx.proj_eq]
    · rw [hx.proj_eq_zero h]; exact G.hasDegree_zero _
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

@[simp] theorem isHomogeneous_proj (d : Γ) (x : A) : G.IsHomogeneous (G.proj d x) :=
  (G.hasDegree_proj d x).isHomogeneous

@[simp] theorem proj_eq_self : G.proj d x = x ↔ G.HasDegree d x :=
  ⟨fun h => h ▸ G.hasDegree_proj d x, HasDegree.proj_eq⟩

@[simp] theorem sum_proj (x : A) : ∑ i ∈ G.degreeSupport x, G.proj i x = x := by
  change (G.coaction x).coeff.sum (fun _ y => y) = x
  induction x using G.induction with
  | deg _ _ hx =>
    rw [hx.coaction, coeff_single, Finsupp.sum_single_index rfl]
  | add _ _ hx hy =>
    rw [map_add, coeff_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hx, hy]

theorem coaction_injective : Function.Injective G.coaction := by
  have h (x) : (G.coaction x).coeff.sum (fun _ y => y) = x := G.sum_proj x
  intro x y hxy
  exact (h x).symm.trans <| by rw [hxy, h]

theorem proj_ext (h : ∀ d, G.proj d x = G.proj d y) : x = y :=
  G.coaction_injective (AddMonoidAlgebra.ext (Finsupp.ext h))

theorem sum_proj_of_subset {s : Finset Γ} (hs : G.degreeSupport x ⊆ s) :
    ∑ d ∈ s, G.proj d x = x := by
  refine (Finset.sum_subset hs ?_).symm.trans (G.sum_proj x)
  intro d _ hd
  simpa using hd

@[simp] theorem degreeSupport_zero : G.degreeSupport 0 = ∅ := by ext; simp

@[simp] theorem degreeSupport_nonempty : (G.degreeSupport x).Nonempty ↔ x ≠ 0 := by
  constructor
  · rintro h rfl; simp at h
  · contrapose!
    intro h
    have he : G.degreeSupport x = ∅ := by simpa using h
    rw [← G.sum_proj x, he, Finset.sum_empty]

variable {G} in
theorem HasDegree.degreeSupport_eq (hx : G.HasDegree d x) (hne : x ≠ 0) : G.degreeSupport x = {d} := by
  ext e
  obtain rfl | h := eq_or_ne d e
  · simp [hx.proj_eq, hne]
  · simp [hx.proj_eq_zero h, Ne.symm h]

theorem proj_mul [DecidableEq Γ] (d : Γ) (x y : A) :
    G.proj d (x * y) =
      ∑ i ∈ G.degreeSupport x, ∑ j ∈ G.degreeSupport y, if i + j = d then G.proj i x * G.proj j y else 0 := by
  rw [← coeff_coaction, map_mul]
  exact coeff_mul ..

section
variable {G}

theorem HasDegree.proj_mul [IsCancelAdd Γ] (hx : G.HasDegree d x) (e : Γ) (y : A) :
    G.proj (d + e) (x * y) = x * G.proj e y := by
  rw [← coeff_coaction, map_mul, hx.coaction, coeff_single_mul_add, coeff_coaction]

theorem HasDegree.proj_mul_right [IsCancelAdd Γ] (hy : G.HasDegree e y) (d : Γ) (x : A) :
    G.proj (d + e) (x * y) = G.proj d x * y := by
  rw [← coeff_coaction, map_mul, hy.coaction, coeff_mul_single_add, coeff_coaction]

theorem HasDegree.proj_mul_of_zero (hx : G.HasDegree 0 x) (e : Γ) (y : A) :
    G.proj e (x * y) = x * G.proj e y := by
  rw [← coeff_coaction, map_mul, hx.coaction, coeff_single_zero_mul, coeff_coaction]

end

/-! ## Degree-zero scalars -/

section
variable (R : Type*) [CommRing R] [Algebra R A]

/-- Degree-zero scalars. -/
class DegreeZeroScalars : Prop where
  hasDegree (c : R) : G.HasDegree 0 (algebraMap R A c)

variable [G.DegreeZeroScalars R]

variable {R} in
@[simp] theorem hasDegree_algebraMap (c : R) : G.HasDegree 0 (algebraMap R A c) :=
  DegreeZeroScalars.hasDegree c

variable {G R} in
theorem HasDegree.smul (hx : G.HasDegree d x) (c : R) : G.HasDegree d (c • x) := by
  rw [Algebra.smul_def]
  simpa only [zero_add] using (G.hasDegree_algebraMap c).mul hx

/-- The degree-`d` space. -/
def homogeneousSubmodule (d : Γ) : Submodule R A where
  __ := G.homogeneousSubgroup d
  smul_mem' c _ h := HasDegree.smul h c

@[simp] theorem mem_homogeneousSubmodule : x ∈ G.homogeneousSubmodule R d ↔ G.HasDegree d x := Iff.rfl

variable {R} in
theorem proj_smul (d : Γ) (c : R) (x : A) :
    G.proj d (c • x) = c • G.proj d x := by
  rw [Algebra.smul_def, Algebra.smul_def, (G.hasDegree_algebraMap c).proj_mul_of_zero]

/-- Projection linear map. -/
def projLinear (d : Γ) : A →ₗ[R] A where
  __ := G.proj d
  map_smul' := G.proj_smul d

@[simp] theorem projLinear_apply (d : Γ) (x : A) :
    G.projLinear R d x = G.proj d x := rfl

end

instance : G.DegreeZeroScalars ℤ where
  hasDegree := G.hasDegree_intCast

/-! ## Degree-preserving maps -/

/-- A degree-preserving map. Usually applied to additive maps. -/
def Respects (f : A → B) : Prop := ∀ ⦃d x⦄, G.HasDegree d x → H.HasDegree d (f x)

namespace Respects
variable {G H}

/-- A degree-preserving map takes homogeneous elements to homogeneous elements. -/
theorem isHomogeneous {f : A → B} (hf : G.Respects H f) : G.IsHomogeneous x → H.IsHomogeneous (f x) := by
  rintro ⟨d, hx⟩
  exact (hf hx).isHomogeneous

variable {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] {f : F}

theorem map_proj (hf : G.Respects H f) (d : Γ) (x : A) :
    f (G.proj d x) = H.proj d (f x) := by
  induction x using G.induction with
  | deg _ _ hx =>
    classical
    rw [hx.proj, (hf hx).proj]
    split
    · rfl
    · exact map_zero f
  | add _ _ ih jh => rw [map_add, map_add, map_add, map_add, ih, jh]

theorem hasDegree_iff (hf : G.Respects H f) (h : Function.Injective f) :
    H.HasDegree d (f x) ↔ G.HasDegree d x := by
  rw [← H.proj_eq_self, ← hf.map_proj, h.eq_iff, G.proj_eq_self]

theorem exists_of_surjective (hf : G.Respects H f) (h : Function.Surjective f)
    {z : B} (hz : H.HasDegree d z) : ∃ x, G.HasDegree d x ∧ f x = z := by
  obtain ⟨x, rfl⟩ := h z
  exact ⟨G.proj d x, G.hasDegree_proj .., (hf.map_proj d x).trans hz.proj_eq⟩

theorem injective (hf : G.Respects H f) (h : ∀ x, G.IsHomogeneous x → f x = 0 → x = 0) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine G.proj_ext fun d => ?_
  rw [map_zero]
  apply h _ (G.isHomogeneous_proj ..)
  rw [hf.map_proj, hx, map_zero]

end Respects

/-- A grading is determined by which elements are homogeneous, with their degrees. -/
theorem ext (G' : Grading Γ A)
    (h : ∀ d x, G.HasDegree d x → G'.HasDegree d x) : G = G' := by
  have h' : G.coaction = G'.coaction := by
    apply DFunLike.ext
    intro x
    induction x using G.induction with
    | deg d x hx => rw [hx.coaction, (h d x hx).coaction]
    | add _ _ ih jh => rw [map_add, map_add, ih, jh]
  cases G; cases G'; cases h'; rfl

section
variable [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]

theorem proj_mul_max (hd : d ∈ G.degreeSupport x) (hd' : ∀ a ∈ G.degreeSupport x, a ≤ d)
    (he : e ∈ G.degreeSupport y) (he' : ∀ b ∈ G.degreeSupport y, b ≤ e) :
    G.proj (d + e) (x * y) = G.proj d x * G.proj e y := by
  rw [G.proj_mul, Finset.sum_eq_single_of_mem d hd]
  · rw [Finset.sum_eq_single_of_mem e he]
    · exact ite_eq_left rfl
    · intro b hb hbe
      exact ite_eq_right (add_lt_add_right (lt_of_le_of_ne (he' b hb) hbe) d).ne
  · intro a ha had
    apply Finset.sum_eq_zero
    intro b hb
    exact ite_eq_right (add_lt_add_of_lt_of_le (lt_of_le_of_ne (hd' a ha) had) (he' b hb)).ne

/-- To test for zero divisors it suffices to test homogeneous elements. -/
theorem noZeroDivisors (h : ∀ x y, G.IsHomogeneous x → G.IsHomogeneous y → x ≠ 0 → y ≠ 0 → x * y ≠ 0) :
    NoZeroDivisors A := by
  rw [noZeroDivisors_iff]
  intro x y hxy
  by_contra! hh
  obtain ⟨d, hd, hd'⟩ := Finset.exists_max_image _ id (G.degreeSupport_nonempty.mpr hh.1)
  obtain ⟨e, he, he'⟩ := Finset.exists_max_image _ id (G.degreeSupport_nonempty.mpr hh.2)
  exact h _ _ (G.isHomogeneous_proj ..) (G.isHomogeneous_proj ..)
    (G.mem_degreeSupport.mp hd) (G.mem_degreeSupport.mp he) (by rw [← G.proj_mul_max hd hd' he he', hxy, map_zero])

end
end Grading
end OAI.RingTheory
