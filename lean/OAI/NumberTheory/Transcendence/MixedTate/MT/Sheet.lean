module

import OAI.NumberTheory.Transcendence.Groups.RationalPoint
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Tri
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import Mathlib.CategoryTheory.Linear.Basic

/-! # Framed fibre functors on extension closures

The structure `Sheet` organizes a choice (not necessarily unique) of graded
coordinates for each object. It will be our main internal interface. This file
also proves the first abelian-category properties by devissage. All the
formalism works **before** vanishing in negative cohomological degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Category Limits Preadditive ZeroObject
open Matrix Groups
open Function (Injective Surjective Bijective Exact)
open Triangulated


/-! ## Line quotients in extension closures -/

section Line

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] {I : Type*} {X Y Z : C}

/-- Having fiber in the putative heart. -/
def HasKernelIn (T : I → C) (f : X ⟶ Y) : Prop :=
  ∃ (K : C) (i : K ⟶ X), TPair i f ∧ Heart T K

variable {T : I → C}

theorem HasKernelIn.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : HasKernelIn T f) (b : HasKernelIn T g) : HasKernelIn T (f ≫ g) := by
  obtain ⟨_, _, c⟩ := tfiber (f ≫ g)
  obtain ⟨_, _, p, h⟩ := a
  obtain ⟨_, _, q, k⟩ := b
  exact ⟨_, _, c, .ext (oct_fiber rfl p q c) h k⟩

/-- Schur family, in a convenient weak form. -/
def LineHom (T : I → C) : Prop :=
  ∀ a b (f : T a ⟶ T b), f ≠ 0 → IsIso f

theorem LineHom.cone (s : LineHom T) (y : Heart T Y) {a : I}
    (f : T a ⟶ Y) (h : f ≠ 0) : ∃ (Z : C) (p : Y ⟶ Z), TPair f p ∧ Heart T Z := by
  induction y using Filt.botInduction with
  | zero e => exact (h (e.eq_of_tgt _ _)).elim
  | step b _ v x ih =>
    obtain ⟨i, p, t⟩ := v
    by_cases e : f ≫ p = 0
    · obtain ⟨u, rfl⟩ := t.lift e
      have := s _ _ u (fun eq => h (by rw [eq, zero_comp]))
      exact ⟨_, _, t.transport (asIso u).symm (Iso.refl _) (Iso.refl _)
        (f' := u ≫ i) (g' := p) (by simp) (by simp), x⟩
    · obtain ⟨_, _, c, k⟩ := ih (f ≫ p) e
      obtain ⟨_, _, d⟩ := tcone f
      have r := (oct_cone rfl d t.right.choose_spec c).left
      exact ⟨_, _, d, .ext (r.transport (shiftShiftNeg _ _) (Iso.refl _) (Iso.refl _))
        (.line _ trivial) k⟩

/-- For a morphism to a filtered object, either its fiber is filtered,
or there is a subsequent projection to a line (with filtered fiber)
killing the morphism.

Proof: induct on the source by removing a bottom line. If this line has
zero image, factor through the quotient. Otherwise, quotient out this line
on both sides. The octahedron gives such a quotient map whose cone agrees
with the original cone; hence its fiber also agrees up to isomorphism.
-/
theorem LineHom.dichotomy (s : LineHom T)
    (x : Heart T X) (y : Heart T Y) (f : X ⟶ Y) :
    HasKernelIn T f ∨ ∃ a, ∃ q : Y ⟶ T a, HasKernelIn T q ∧ f ≫ q = 0 := by
  induction x using Filt.botInduction generalizing Y with
  | zero e =>
    rcases y.top with z|⟨a, _, _, ⟨i, q, t⟩, h⟩
    · obtain ⟨K, i, t⟩ := tfiber f
      have ji := t.iso_f.mpr z
      exact .inl ⟨_, _, t, .zero (e.of_iso (asIso i))⟩
    · exact .inr ⟨a, q, ⟨_, _, t, h⟩, e.eq_of_src _ _⟩
  | step b _ v h ih =>
    obtain ⟨i, p, t⟩ := v
    by_cases e : i ≫ f = 0
    · obtain ⟨g, rfl⟩ := t.desc e
      rcases ih y g with k|⟨a, q, hq, r⟩
      · exact .inl (.comp ⟨_, _, t, .line _ trivial⟩ k)
      · exact .inr ⟨a, q, hq, by rw [assoc, r, comp_zero]⟩
    obtain ⟨_, r, u, h'⟩ := s.cone y (i ≫ f) e
    obtain ⟨_, _, d⟩ := tcone f
    let o := someOctahedron rfl t.choose_spec d.choose_spec u.choose_spec
    have t' := TPair.of_mem o.mem
    rcases ih h' o.m₁ with ⟨_, _, s₁, k⟩|⟨a, q, hq, h₀⟩
    · obtain ⟨j⟩ := s₁.fiber_iso t'.left.choose_spec (Iso.refl _) (Iso.refl _) (by simp)
      exact .inl ⟨_, _, d.left.choose_spec, k.iso j⟩
    · exact .inr ⟨a, r ≫ q, .comp ⟨_, _, u, .line _ trivial⟩ hq, by
        rw [← assoc, ← o.comm₁, assoc, h₀, comp_zero]⟩

end Line

/-! ## Sheet definitions -/

/-- A set of objects (`Sheet.Obj`) of a category `C`, possibly with structure
(over one base object we may have several 'frames'), equipped with
matrix realization and distinguished 'lines'. In the application to mixed
Tate motives, the base object is an effective geometric motive,
the extra data include frames; the realizations are de Rham matrices in
those frames. -/
structure Sheet (C : Type*) [Category* C] where
  Obj : Type*
  base : Obj → C
  shape : Obj → FI
  degree (X : Obj) : shape X → ℤ
  matrix (X Y : Obj) (f : base X ⟶ base Y) : Matrix (shape Y) (shape X) ℂ
  line : ℕ → Obj

namespace Sheet

section

variable {C : Type*} [Category* C] {S : Sheet C} {X Y Z : S.Obj}

-- Field notation aliases on framed objects
abbrev Obj.obj (X : S.Obj) := S.base X
abbrev Obj.ι (X : S.Obj) : Type := S.shape X
abbrev Obj.d (X : S.Obj) : X.ι → ℤ := S.degree X
abbrev Obj.V (X : S.Obj) := X.ι → ℂ
abbrev Obj.hom (X Y : S.Obj) := X.obj ⟶ Y.obj

abbrev T (S : Sheet C) (a : ℕ) : C := (S.line a).obj

/-- Fibre matrix. -/
abbrev mat (f : X.obj ⟶ Y.obj) : Matrix Y.ι X.ι ℂ := S.matrix X Y f

/-- Map on fibres. -/
def act (f : X.obj ⟶ Y.obj) : X.V →ₗ[ℂ] Y.V := (mat f).mulVecLin

theorem act_eq (f : X.obj ⟶ Y.obj) (v : X.V) : act f v = mat f *ᵥ v := rfl

/-- Size of fibre. -/
def Obj.dim (X : S.Obj) : ℕ := Fintype.card X.ι

end

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Basic sheet hypotheses.

* Objects cover precisely the heart (assume literal surjectivity; in
applications one can add formal isomorphism data).
* Realization additive, rational, graded.
* Triangles realize to short exact sequences.
* Lines one-dimensional, Schur property and extension-order property. -/
class Good (S : Sheet C) : Prop where
  heart (X : S.Obj) : Heart S.T X.obj
  cover (X : C) : Heart S.T X → ∃ x : S.Obj, x.obj = X
  id (X : S.Obj) : mat (𝟙 X.obj) = 1
  comp {X Y Z : S.Obj} (f : X.hom Y) (g : Y.hom Z) : mat (f ≫ g) = mat g * mat f
  add {X Y : S.Obj} (f g : X.hom Y) : mat (f + g) = mat f + mat g
  rat {X Y : S.Obj} (f : X.hom Y) : IsRationalPoint ℚ (mat f)
  graded {X Y : S.Obj} (f : X.hom Y) : ShiftHomog Y.d X.d 0 (mat f)
  seq {X Y Z : S.Obj} {f : X.hom Y} {g : Y.hom Z} :
    TPair f g → Injective (act f) ∧ Surjective (act g) ∧ Exact (act f) (act g)
  one_dim (a : ℕ) : (S.line a).dim = 1
  one_d (a : ℕ) (i : (S.line a).ι) : (S.line a).d i = a
  schur : LineHom S.T
  ordered (a b : ℕ) : a ≤ b → Vanish (S.T b) ((S.T a)⟦(1:ℤ)⟧)

variable [IsTriangulated C] {S : Sheet C} [S.Good] {X Y Z : S.Obj}

omit [IsTriangulated C] in
theorem Obj.heart (X : S.Obj) : Heart S.T X.obj := Good.heart X

omit [IsTriangulated C] in
theorem act_id (x : X.V) : act (𝟙 X.obj) x = x := by
  rw [act_eq, Good.id, one_mulVec]

omit [IsTriangulated C] in
theorem act_comp (f : X.hom Y) (g : Y.hom Z) (x : X.V) :
    act (f ≫ g) x = act g (act f x) := by
  rw [act_eq, act_eq, act_eq, mulVec_mulVec, Good.comp]

omit [IsTriangulated C] in
theorem act_add (f g : X.hom Y) : act (f + g) = act f + act g := by
  rw [act, Good.add, mulVecLin_add]
  rfl

omit [IsTriangulated C] in
theorem act_zero : act (0 : X.hom Y) = 0 := by
  apply add_left_cancel (a := act (0 : X.hom Y))
  rw [← act_add, add_zero, add_zero]

omit [IsTriangulated C] in
theorem act_zero_apply (x : X.V) : act (0 : X.hom Y) x = 0 := by rw [act_zero]; rfl

def actAdd (X Y : S.Obj) : X.hom Y →+ (X.V →ₗ[ℂ] Y.V) :=
  ⟨⟨act, act_zero⟩, act_add⟩

def actLin [Linear ℚ C] (X Y : S.Obj) :
    X.hom Y →ₗ[ℚ] (X.V →ₗ[ℂ] Y.V) :=
  (actAdd X Y).toRatLinearMap

omit [IsTriangulated C] in
theorem act_smul [Linear ℚ C] (r : ℚ) (f : X.hom Y) :
    act (r • f) = r • act f := map_smul (actLin X Y) r f

omit [IsTriangulated C] in
theorem act_bijective (f : X.hom Y) [IsIso f] : Bijective (act f) := by
  apply Function.bijective_iff_has_inverse.mpr
  exact ⟨act (inv f),
    fun x => by rw [← act_comp, IsIso.hom_inv_id, act_id],
    fun x => by rw [← act_comp, IsIso.inv_hom_id, act_id]⟩

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Preadditive C] [HasShift C ℤ] in
theorem Obj.dim_eq (X : S.Obj) : X.dim = Module.finrank ℂ X.V :=
  (Module.finrank_pi _).symm

omit [IsTriangulated C] in
theorem dim_eq (t : TVert X.obj Y.obj Z.obj) : Y.dim = X.dim + Z.dim := by
  obtain ⟨f, g, p⟩ := t
  obtain ⟨a, b, c⟩ := Good.seq p
  rw [X.dim_eq, Y.dim_eq, Z.dim_eq,
    ← (act g).finrank_range_add_finrank_ker, c.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj a, LinearMap.range_eq_top.mpr b,
    finrank_top, add_comm]

omit [IsTriangulated C] in
theorem dim_iso (e : X.obj ≅ Y.obj) : X.dim = Y.dim := by
  rw [X.dim_eq, Y.dim_eq]
  exact (LinearEquiv.ofBijective _ (act_bijective e.hom)).finrank_eq

theorem topLine (X : S.Obj) :
    IsZero X.obj ∨ ∃ (a : ℕ) (K : S.Obj), TVert K.obj X.obj (S.T a) := by
  rcases X.heart.top with e | ⟨a, _, A, t, h⟩
  · exact .inl e
  obtain ⟨K, rfl⟩ := Good.cover A h
  exact .inr ⟨a, K, t⟩

theorem dim_zero_iff (X : S.Obj) : X.dim = 0 ↔ IsZero X.obj := by
  constructor
  · intro h
    rcases topLine X with e | ⟨a, _, t⟩
    · exact e
    · rw [dim_eq t, Good.one_dim] at h
      cases h
  · intro h
    have z := dim_eq (TVert.zero_left h (Iso.refl X.obj))
    omega

theorem subsingleton_iff (X : S.Obj) : Subsingleton X.V ↔ IsZero X.obj := by
  rw [← dim_zero_iff, X.dim_eq, Module.finrank_zero_iff]

theorem isZero_of_all (X : S.Obj) (e : ∀ x : X.V, x = 0) : IsZero X.obj :=
  (subsingleton_iff X).mp ⟨fun x y => (e x).trans (e y).symm⟩

theorem zero_vec (h : IsZero X.obj) (x : X.V) : x = 0 :=
  ((subsingleton_iff X).mpr h).allEq _ _

omit [IsTriangulated C] in
theorem exists_zero (S : Sheet C) [S.Good] : ∃ X : S.Obj, IsZero X.obj := by
  obtain ⟨X, e⟩ := Good.cover (S := S) _ (.zero (isZero_zero C))
  exact ⟨X, e.symm ▸ isZero_zero C⟩

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Preadditive C] [HasShift C ℤ] in
/-- Strong induction on the dimension. -/
@[elab_as_elim]
theorem dimInduction {motive : S.Obj → Prop} (X : S.Obj)
    (step : ∀ X, (∀ Y, Y.dim < X.dim → motive Y) → motive X) : motive X :=
  (measure Obj.dim).wf.induction X step

/-- Image factorization exists (both arrows come with triangle witnesses).
Iterate the dichotomy shrinking the target. -/
theorem image (f : X.hom Y) :
    ∃ (K M Q : S.Obj) (a : K.hom X) (b : X.hom M) (c : M.hom Y) (d : Y.hom Q),
      TPair a b ∧ TPair c d ∧ f = b ≫ c := by
  induction Y using dimInduction with
  | step Y ih =>
    rcases Good.schur.dichotomy X.heart Y.heart f with ⟨A, _, p, h⟩|⟨i, q, ⟨A, m, p, h⟩, e⟩
    · obtain ⟨K, rfl⟩ := Good.cover A h
      obtain ⟨Q, z⟩ := exists_zero S
      exact ⟨K, Y, Q, _, f, 𝟙 _, 0, p, .of_iso_f z inferInstance, (comp_id _).symm⟩
    · obtain ⟨L, rfl⟩ := Good.cover A h
      obtain ⟨g, rfl⟩ := p.lift e
      have lt : L.dim < Y.dim := by rw [dim_eq p.vert, Good.one_dim]; omega
      obtain ⟨K, M, Q, _, b, c, _, t, r, rfl⟩ := ih L lt g
      obtain ⟨B, d, u⟩ := tcone (c ≫ m)
      obtain ⟨P, rfl⟩ := Good.cover B (.ext (oct_cone rfl r p u) Q.heart (.line _ trivial))
      exact ⟨K, M, P, _, b, c ≫ m, d, t, u, assoc ..⟩

/-- Faithfulness. -/
theorem act_injective : Injective (act (X := X) (Y := Y)) := by
  apply (injective_iff_map_eq_zero (actAdd X Y)).mpr
  intro f h
  obtain ⟨_, M, _, _, b, c, _, t, r, rfl⟩ := image f
  change act (b ≫ c) = 0 at h
  have z : IsZero M.obj := by
    apply isZero_of_all
    intro m
    obtain ⟨x, rfl⟩ := (Good.seq t).2.1 m
    apply (Good.seq r).1
    rw [map_zero, ← act_comp, h]
    rfl
  rw [z.eq_of_tgt b 0, zero_comp]

theorem pair_left_iso {f : X.hom Y} {g : Y.hom Z} (t : TPair f g)
    (h : Surjective (act f)) : IsIso f := by
  apply t.iso_f.mpr
  apply isZero_of_all
  intro z
  obtain ⟨y, rfl⟩ := (Good.seq t).2.1 z
  exact ((Good.seq t).2.2 y).2 (h y)

theorem pair_right_iso {f : X.hom Y} {g : Y.hom Z} (t : TPair f g)
    (h : Injective (act g)) : IsIso g := by
  apply t.iso_g.mpr
  apply isZero_of_all
  intro x
  apply (Good.seq t).1
  apply h
  rw [map_zero, map_zero]
  exact ((Good.seq t).2.2 _).2 ⟨x, rfl⟩

theorem cokernel (f : X.hom Y) (h : Injective (act f)) :
    ∃ (Q : S.Obj) (p : Y.hom Q), TPair f p := by
  obtain ⟨_, _, Q, _, b, c, d, t, r, rfl⟩ := image f
  have : IsIso b := pair_right_iso t fun x y e => h (by rw [act_comp, act_comp, e])
  exact ⟨Q, d, r.transport (asIso b).symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)⟩

theorem kernel (f : X.hom Y) (h : Surjective (act f)) :
    ∃ (K : S.Obj) (i : K.hom X), TPair i f := by
  obtain ⟨K, _, _, a, b, c, _, t, r, rfl⟩ := image f
  have : IsIso c := by
    apply pair_left_iso r
    intro y
    obtain ⟨x, rfl⟩ := h y
    exact ⟨_, (act_comp b c x).symm⟩
  exact ⟨K, a, t.transport (Iso.refl _) (Iso.refl _) (asIso c) (by simp) (by simp)⟩

theorem iso_of_bijective (f : X.hom Y) (h : Bijective (act f)) : IsIso f := by
  obtain ⟨_, _, t⟩ := cokernel f h.1
  exact pair_left_iso t h.2

/-- The subobject generated by the vector is the whole thing, tested dually. -/
def Cyclic {X : S.Obj} (x : X.V) : Prop :=
  ∀ (Y : S.Obj) (f : X.hom Y), act f x = 0 → f = 0

theorem Cyclic.quot {x : X.V} (h : Cyclic x) (p : X.hom Y) (e : Surjective (act p)) :
    Cyclic (act p x) := by
  intro Z f k
  have r := h Z (p ≫ f) (by rw [act_comp]; exact k)
  apply act_injective
  refine LinearMap.ext fun y => ?_
  obtain ⟨w, rfl⟩ := e y
  rw [← act_comp, r, act_zero_apply, act_zero_apply]

theorem Cyclic.epi (p : X.hom Y) (x : X.V) (h : Cyclic (act p x)) :
    Surjective (act p) := by
  obtain ⟨_, _, Q, _, b, c, d, t, r, rfl⟩ := image p
  have z := h Q d (by rw [act_comp, ← act_comp c, r.zero, act_zero_apply])
  intro y
  obtain ⟨m, rfl⟩ := ((Good.seq r).2.2 y).mp (by rw [z, act_zero_apply])
  obtain ⟨w, rfl⟩ := (Good.seq t).2.1 m
  exact ⟨w, act_comp ..⟩

theorem exists_cyclic (x : X.V) :
    ∃ (Y : S.Obj) (i : Y.hom X) (y : Y.V), Injective (act i) ∧ act i y = x ∧ Cyclic y := by
  induction X using dimInduction with
  | step X ih =>
    by_cases h : Cyclic x
    · exact ⟨X, 𝟙 _, x, (act_bijective _).1, act_id _, h⟩
    unfold Cyclic at h
    push Not at h
    obtain ⟨_, f, k, n⟩ := h
    obtain ⟨K, M, _, a, b, c, _, t, r, rfl⟩ := image f
    have lt : K.dim < X.dim := by
      rw [dim_eq t.vert]
      have : M.dim ≠ 0 := fun e => n (by rw [((dim_zero_iff _).mp e).eq_of_tgt b 0, zero_comp])
      omega
    have z : act b x = 0 := (Good.seq r).1 (by rw [map_zero, ← act_comp]; exact k)
    obtain ⟨v, rfl⟩ := ((Good.seq t).2.2 x).mp z
    obtain ⟨Y, i, y, j, rfl, g⟩ := ih K lt v
    exact ⟨Y, i ≫ a, y, fun u w e => j ((Good.seq t).1 (by rwa [← act_comp, ← act_comp])),
      act_comp .., g⟩

end Sheet

/-! ## Homogeneous coordinates -/

section

variable {ι κ : Type} {d : ι → ℤ} {e : κ → ℤ} {a b r : ℤ}
  {x y : ι → ℂ} {M : Matrix κ ι ℂ}

/-- Coordinate vector in a single grade. -/
def At (d : ι → ℤ) (a : ℤ) (x : ι → ℂ) : Prop :=
  ∀ i, d i ≠ a → x i = 0

def part (d : ι → ℤ) (a : ℤ) : Module.End ℂ (ι → ℂ) where
  toFun x i := if d i = a then x i else 0
  map_add' _ _ := funext fun i => by by_cases h : d i = a <;> simp [h]
  map_smul' _ _ := funext fun i => by by_cases h : d i = a <;> simp [h]

theorem part_apply (d : ι → ℤ) (a : ℤ) (x : ι → ℂ) (i : ι) :
    part d a x i = if d i = a then x i else 0 := rfl

theorem at_part (d : ι → ℤ) (a : ℤ) (x : ι → ℂ) : At d a (part d a x) :=
  fun _ h => by rw [part_apply, ite_eq_right h]

theorem At.part_self (h : At d a x) : part d a x = x := by
  funext i; rw [part_apply]
  split
  · rfl
  · exact (h _ ‹_›).symm

theorem At.part_ne (h : At d a x) (e : a ≠ b) : part d b x = 0 := by
  funext i; rw [part_apply]
  split
  · exact h i (by omega)
  · rfl

theorem At.zero : At d a 0 := fun _ _ => rfl

theorem At.add (h : At d a x) (k : At d a y) : At d a (x + y) :=
  fun i r => by rw [Pi.add_apply, h i r, k i r, add_zero]

theorem At.sub (h : At d a x) (k : At d a y) : At d a (x - y) :=
  fun i r => by rw [Pi.sub_apply, h i r, k i r, sub_zero]

theorem At.smul (h : At d a x) (z : ℂ) : At d a (z • x) :=
  fun i r => by rw [Pi.smul_apply, h i r, smul_zero]

theorem part_mulVec [Fintype ι] (h : ShiftHomog e d r M) (s : b = a + r) :
    part e b (M *ᵥ x) = M *ᵥ part d a x := by
  funext i; rw [part_apply]
  split
  · apply Finset.sum_congr rfl
    intro j _
    rw [part_apply]
    split
    · rfl
    · change M i j * x j = M i j * 0; rw [h (i := i) (j := j) (by omega), zero_mul, zero_mul]
  · symm
    apply Finset.sum_eq_zero
    intro j _
    rw [part_apply]
    split
    · change M i j * x j = 0; rw [h (i := i) (j := j) (by omega), zero_mul]
    · rw [mul_zero]

theorem At.mulVec [Fintype ι] (h : At d a x) (m : ShiftHomog e d r M)
    (s : b = a + r) : At e b (M *ᵥ x) := by
  rw [← h.part_self, ← part_mulVec m s]
  exact at_part _ _ _

/-- Rational homogeneous input. -/
structure Point (d : ι → ℤ) (a : ℤ) (x : ι → ℂ) : Prop where
  grade : At d a x
  rat : IsRationalPoint ℚ x

theorem Point.zero : Point d a 0 := by
  refine ⟨.zero, isRationalPoint_pi_iff.mpr fun _ => ?_⟩
  exact isRationalPoint_zero

theorem Point.add (h : Point d a x) (k : Point d a y) : Point d a (x+y) := by
  refine ⟨h.grade.add k.grade, isRationalPoint_pi_iff.mpr fun i => ?_⟩
  exact (isRationalPoint_pi_iff.mp h.rat i).add (isRationalPoint_pi_iff.mp k.rat i)

theorem rat_mulVec [Fintype ι]
    (m : IsRationalPoint ℚ M) (h : IsRationalPoint ℚ x) :
    IsRationalPoint ℚ (M *ᵥ x) :=
  fun σ r => by rw [twist_matrix_mulVec, m σ r, h σ r]

theorem Point.mulVec [Fintype ι] (h : Point d a x) (m : ShiftHomog e d r M)
    (mr : IsRationalPoint ℚ M) (s : b = a + r) : Point e b (M *ᵥ x) :=
  ⟨h.grade.mulVec m s, rat_mulVec mr h.rat⟩

variable [DecidableEq ι]

def basisVec (i : ι) : ι → ℂ := Pi.single i 1

@[simp] theorem basisVec_self (i : ι) : basisVec i i = 1 := Pi.single_eq_same ..

theorem basisVec_ne_zero (i : ι) : basisVec i ≠ 0 :=
  fun h => one_ne_zero ((basisVec_self i).symm.trans (congrFun h i))

theorem point_basis (d : ι → ℤ) (i : ι) : Point d (d i) (basisVec i) := by
  refine ⟨fun j h => Pi.single_eq_of_ne (fun e => h (congrArg d e)) _,
    isRationalPoint_pi_iff.mpr fun j => ?_⟩
  rw [basisVec, Pi.single_apply]
  split
  · exact isRationalPoint_one
  · exact isRationalPoint_zero

theorem mem_of_basisVec [Fintype ι] {U : Submodule ℂ (ι → ℂ)}
    (h : ∀ i, x i ≠ 0 → basisVec i ∈ U) : x ∈ U := by
  have s : ∑ i, x i • basisVec i = x := by
    funext j; simp [basisVec, Finset.sum_apply, Pi.single_apply]
  rw [← s]
  apply Submodule.sum_mem
  intro i _
  by_cases e : x i = 0
  · rw [e, zero_smul]
    exact U.zero_mem
  · exact U.smul_mem _ (h i e)

end

open Sheet
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {S : Sheet C} [S.Good] {X Y Z : S.Obj}
  {a b : ℤ} {x : X.V}

omit [IsTriangulated C] in
theorem At.act (h : At X.d a x) (f : X.hom Y) : At Y.d a (act f x) :=
  h.mulVec (Good.graded f) (by omega)

omit [IsTriangulated C] in
theorem Point.act (h : Point X.d a x) (f : X.hom Y) : Point Y.d a (act f x) :=
  h.mulVec (Good.graded f) (Good.rat f) (by omega)

namespace Sheet

omit [IsTriangulated C] in
theorem part_act (a : ℤ) (f : X.hom Y) (x : X.V) :
    part Y.d a (act f x) = act f (part X.d a x) :=
  part_mulVec (Good.graded f) (by omega)

omit [IsTriangulated C] in
theorem twist_act (f : X.hom Y) (σ : GalC) (h : Fixes σ ℚ) (x : X.V) :
    twist σ (act f x) = act f (twist σ x) := by
  rw [act_eq, twist_matrix_mulVec, Good.rat f σ h]; rfl

omit [IsTriangulated C] in
theorem at_of_mono {f : X.hom Y} (i : Injective (act f))
    (h : At Y.d a (act f x)) : At X.d a x := by
  have e : part X.d a x = x := i (by rw [← part_act, h.part_self])
  rw [← e]; exact at_part _ _ _

omit [IsTriangulated C] in
theorem point_of_mono {f : X.hom Y} (i : Injective (act f))
    (h : Point Y.d a (act f x)) : Point X.d a x :=
  ⟨at_of_mono i h.grade, fun σ r => i (by rw [← twist_act f σ r, h.rat σ r])⟩

omit [IsTriangulated C] in
theorem epi_at {f : X.hom Y} (e : Surjective (act f))
    {y : Y.V} (h : At Y.d a y) : ∃ x, At X.d a x ∧ act f x = y := by
  obtain ⟨x, rfl⟩ := e y
  exact ⟨_, at_part _ _ x, by rw [← part_act, h.part_self]⟩

/-! ## Weight support -/

/-- All coordinates in a set of degrees. -/
def Support (X : S.Obj) (p : ℤ → Prop) : Prop :=
  ∀ i, p (X.d i)

namespace Support

variable {p : ℤ → Prop}

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Preadditive C] [HasShift C ℤ] in
theorem zero_vec (s : Support X p) (u : ¬ p a) (h : At X.d a x) : x = 0 :=
  funext fun i => h i (fun e => u (e ▸ s i))

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Preadditive C] [HasShift C ℤ] in
theorem of_zero_vec (h : ∀ a, ¬ p a → ∀ x, At X.d a x → x = 0) : Support X p :=
  fun i => by
    by_contra r
    exact basisVec_ne_zero i (h _ r _ (point_basis X.d i).grade)

omit [IsTriangulated C] in
theorem mono {f : X.hom Y} (s : Support Y p) (i : Injective (act f)) : Support X p :=
  of_zero_vec fun _ u _ h => i (by rw [map_zero]; exact s.zero_vec u (h.act f))

omit [IsTriangulated C] in
theorem epi {f : X.hom Y} (s : Support X p) (e : Surjective (act f)) : Support Y p := by
  apply of_zero_vec; intro a u y h
  obtain ⟨x, k, rfl⟩ := epi_at e h
  rw [s.zero_vec u k, map_zero]

omit [IsTriangulated C] in
theorem ext (t : TVert X.obj Y.obj Z.obj) (x : Support X p) (z : Support Z p) :
    Support Y p := by
  obtain ⟨i, j, t⟩ := t
  apply of_zero_vec; intro a u y h
  obtain ⟨v, rfl⟩ := ((Good.seq t).2.2 y).mp (z.zero_vec u (h.act j))
  rw [x.zero_vec u (at_of_mono (Good.seq t).1 h), map_zero]

theorem zero (e : IsZero X.obj) : Support X p :=
  of_zero_vec fun _ _ _ _ => Sheet.zero_vec e _

omit [IsTriangulated C] in
theorem line_iff (n : ℕ) : Support (S.line n) p ↔ p n := by
  have d : Fintype.card (S.line n).ι = 1 := Good.one_dim n
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by rw [d]; decide))
  exact ⟨fun h => by rw [← Good.one_d _ i]; exact h i,
    fun h j => by rw [Good.one_d]; exact h⟩

theorem filt (h : Support X p) : Filt S.T (fun n => p n) X.obj := by
  induction X using dimInduction with
  | step X ih =>
    rcases topLine X with e | ⟨a, K, _, _, t⟩
    · exact .zero e
    have lt : K.dim < X.dim := by rw [dim_eq t.vert, Good.one_dim]; omega
    exact .ext t.vert (ih K lt (h.mono (Good.seq t).1))
      (.line a ((line_iff _).mp (h.epi (Good.seq t).2.1)))

theorem of_filt (h : Filt S.T (fun n => p n) X.obj) : Support X p := by
  induction X using dimInduction with
  | step X ih =>
    rcases h.top with e | ⟨a, u, A, t, k⟩
    · exact zero e
    obtain ⟨K, rfl⟩ := Good.cover A k.heart
    have lt : K.dim < X.dim := by rw [dim_eq t, Good.one_dim]; omega
    exact ext t (ih K lt k) ((line_iff a).mpr u)

end Support

theorem Obj.nonneg (X : S.Obj) : Support X (0 ≤ ·) :=
  .of_filt (X.heart.mono fun _ _ => Int.natCast_nonneg _)

theorem cut (X : S.Obj) (a : ℤ) :
    ∃ Y Z : S.Obj, TVert Y.obj X.obj Z.obj ∧ Support Y (a ≤ ·) ∧ Support Z (· < a) := by
  obtain ⟨A, B, t, h, k⟩ :=
    X.heart.sort_of_vanish (fun i _ => le_or_gt a i)
      (fun i hi j hj => Good.ordered i j (by omega))
  obtain ⟨Y, rfl⟩ := Good.cover A h.heart
  obtain ⟨Z, rfl⟩ := Good.cover B k.heart
  exact ⟨Y, Z, t, .of_filt h, .of_filt k⟩

omit [IsTriangulated C] in
theorem rat_act (f : X.hom Y) (h : IsRationalPoint ℚ x) :
    IsRationalPoint ℚ (act f x) := rat_mulVec (Good.rat f) h

/-! ## Pure objects -/

abbrev Pure (X : S.Obj) (n : ℕ) := Support X (· = n)

omit [IsTriangulated C] in
theorem line_pure (n : ℕ) : Pure (S.line n) n :=
  (Support.line_iff n).mpr rfl

omit [IsTriangulated C] in
theorem line_coord (S : Sheet C) [S.Good] (n : ℕ) :
    ∃ i : (S.line n).ι, ∀ j, j = i :=
  Fintype.card_eq_one_iff.mp (Good.one_dim n)

def idx (S : Sheet C) [S.Good] (n : ℕ) := (S.line_coord n).choose

omit [IsTriangulated C] in
theorem eq_idx (n : ℕ) (j : (S.line n).ι) : j = S.idx n :=
  (S.line_coord n).choose_spec j

/-- Unit vector on a line. -/
def oneV (S : Sheet C) (n : ℕ) : (S.line n).V := fun _ => 1

omit [IsTriangulated C] in
theorem point_oneV (S : Sheet C) [S.Good] (n : ℕ) :
    Point (S.line n).d n (S.oneV n) :=
  ⟨fun i h => (h (Good.one_d n i)).elim,
    isRationalPoint_pi_iff.mpr fun _ => isRationalPoint_one⟩

omit [IsTriangulated C] in
theorem oneV_ne (S : Sheet C) [S.Good] (n : ℕ) : S.oneV n ≠ 0 :=
  fun h => one_ne_zero (congrFun h (S.idx n))

variable {n : ℕ}

omit [IsTriangulated C] in
theorem line_eq (v : (S.line n).V) : v = v (S.idx n) • S.oneV n := by
  funext i; rw [eq_idx n i, Pi.smul_apply, smul_eq_mul]
  exact (mul_one _).symm

omit [IsTriangulated C] in
theorem line_span {w : (S.line n).V} (h : w ≠ 0) (v : (S.line n).V) :
    ∃ z : ℂ, v = z • w := by
  have h' : w (S.idx n) ≠ 0 := by
    intro e; apply h; rw [line_eq w, e, zero_smul]

  exact ⟨v (S.idx n) / w (S.idx n), by
    conv_rhs => arg 2; rw [line_eq w]
    rw [smul_smul, div_mul_cancel₀ _ h']; exact line_eq v⟩

private def BiFull (X : S.Obj) (n : ℕ) : Prop :=
  (∀ v : X.V, IsRationalPoint ℚ v → ∃ f : (S.line n).hom X, act f (S.oneV n) = v) ∧
  (∀ L : X.V →ₗ[ℂ] ℂ, (∀ x, IsRationalPoint ℚ x → IsRationalPoint ℚ (L x)) →
    ∃ f : X.hom (S.line n), ∀ x, act f x = L x • S.oneV n)

variable [Linear ℚ C]

omit [IsTriangulated C] in
private theorem act_scalar (r : ℚ) (x : X.V) :
    act (r • 𝟙 X.obj) x = (r:ℂ) • x := by
  rw [act_smul, LinearMap.smul_apply, act_id, Rat.cast_smul_eq_qsmul]

omit [IsTriangulated C] in
private theorem line_full (n : ℕ) : BiFull (S.line n) n := by
  have cast : ∀ z : ℂ, IsRationalPoint ℚ z → ∃ r : ℚ, (r:ℂ) = z := by
    intro z h; simpa using isRationalPoint_iff.mp h
  constructor
  · intro v h
    obtain ⟨r, e⟩ := cast _ (isRationalPoint_pi_iff.mp h (S.idx n))
    exact ⟨r • 𝟙 _, by rw [act_scalar, e]; exact (line_eq v).symm⟩
  · intro L h
    obtain ⟨r, e⟩ := cast _ (h _ (S.point_oneV n).rat)
    refine ⟨r • 𝟙 _, fun v => ?_⟩
    rw [act_scalar, e, line_eq v, map_smul, smul_eq_mul, smul_smul]
    rw [mul_comm (L _)]

omit [Linear ℚ C] [IsTriangulated C] in
private theorem bi_join
    (e : Y.obj ≅ X.obj ⊞ Z.obj) (x : BiFull X n) (z : BiFull Z n) :
    BiFull Y n := by
  let l : X.hom Y := biprod.inl ≫ e.inv
  let r : Z.hom Y := biprod.inr ≫ e.inv
  let p : Y.hom X := e.hom ≫ biprod.fst
  let q : Y.hom Z := e.hom ≫ biprod.snd
  have t : p ≫ l + q ≫ r = 𝟙 _ := by
    dsimp [p, q, l, r]
    rw [assoc, assoc, ← comp_add, ← assoc biprod.fst, ← assoc biprod.snd,
      ← add_comp, biprod.total, id_comp, e.hom_inv_id]
  have s (v : Y.V) : act l (act p v) + act r (act q v) = v := by
    rw [← act_comp, ← act_comp, ← LinearMap.add_apply, ← act_add, t, act_id]
  constructor
  · intro v h
    obtain ⟨f, hf⟩ := x.1 _ (rat_act p h)
    obtain ⟨g, hg⟩ := z.1 _ (rat_act q h)
    exact ⟨f ≫ l + g ≫ r, by
      rw [act_add, LinearMap.add_apply, act_comp, act_comp, hf, hg, s]⟩
  · intro L h
    obtain ⟨f, hf⟩ := x.2 (L.comp (act l)) (fun _ a => h _ (rat_act l a))
    obtain ⟨g, hg⟩ := z.2 (L.comp (act r)) (fun _ a => h _ (rat_act r a))
    exact ⟨p ≫ f + q ≫ g, fun v => by
      rw [act_add, LinearMap.add_apply, act_comp, act_comp, hf, hg,
        LinearMap.comp_apply, LinearMap.comp_apply, ← add_smul, ← map_add, s]⟩

private theorem pure_full (h : Pure X n) : BiFull X n := by
  induction X using dimInduction with
  | step X ih =>
    rcases h.filt.top with e | ⟨a, eq, A, t, k⟩
    · constructor
      · exact fun _ _ => ⟨0, ((subsingleton_iff X).mpr e).allEq _ _⟩
      · exact fun _ _ => ⟨0, fun x => by rw [zero_vec e x, map_zero, map_zero, zero_smul]⟩
    · have : a = n := by exact_mod_cast eq
      subst a
      obtain ⟨K, rfl⟩ := Good.cover A k.heart
      have lt : K.dim < X.dim := by rw [dim_eq t, Good.one_dim]; omega
      refine bi_join (t.iso_split ?_).some (ih K lt (.of_filt k)) (line_full n)
      exact (k.shift 1).vanish_to fun i ei => Good.ordered i n (by omega)

theorem pure_lift (h : Pure X n) (r : IsRationalPoint ℚ x) :
    ∃ f : (S.line n).hom X, act f (S.oneV n) = x :=
  (pure_full h).1 x r

theorem pure_proj (h : Pure X n) (i : X.ι) :
    ∃ f : X.hom (S.line n), ∀ x, act f x = x i • S.oneV n :=
  (pure_full h).2 (LinearMap.proj i) (fun _ r => isRationalPoint_pi_iff.mp r i)

/-! ## Shape of a cyclic object -/

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [HasShift C ℤ] in
theorem Cyclic.isZero (c : Cyclic x) (z : x = 0) : IsZero X.obj :=
  (IsZero.iff_id_eq_zero _).mpr (c X _ (by rw [z, map_zero]))

omit [Linear ℚ C] in
theorem Cyclic.lower (c : Cyclic x) (h : At X.d a x) : Support X (a ≤ ·) := by
  obtain ⟨Y, Z, ⟨i, p, t⟩, l, k⟩ := cut X a
  have e := k.zero_vec (lt_irrefl a) (h.act p)
  obtain ⟨v, rfl⟩ := ((Good.seq t).2.2 _).mp e
  exact l.epi (c.epi i v)

/-- In the input grade, the fibre is spanned by the cyclic input. -/
theorem Cyclic.span (c : Cyclic x) (h : Point X.d n x)
    {w : X.V} (hw : At X.d n w) : ∃ r : ℂ, w = r • x := by
  obtain ⟨Y, Z, ⟨i, p, t⟩, l, k⟩ := cut X ((n:ℤ)+1)
  have s := Good.seq t
  have lz := (c.lower h.grade).epi s.2.1
  have pure : Pure Z n := by
    intro j; have := lz j; have := k j; omega
  obtain ⟨f, hf⟩ := pure_lift pure (h.act p).rat
  have cf : Cyclic (act f (S.oneV n)) := by rw [hf]; exact c.quot p s.2.1
  obtain ⟨v, hv⟩ := cf.epi _ _ (act p w)
  obtain ⟨r, rfl⟩ := line_span (S.oneV_ne n) v
  refine ⟨r, sub_eq_zero.mp ?_⟩
  obtain ⟨v, hv'⟩ := (s.2.2 (w - r • x)).mp
    (by rw [map_sub, map_smul, ← hv, map_smul, hf, sub_self])
  have g := hw.sub (h.grade.smul r)
  rw [← hv'] at g ⊢
  rw [l.zero_vec (by omega) (at_of_mono s.1 g), map_zero]

theorem Cyclic.head (c : Cyclic x) (h : Point X.d n x) (z : x ≠ 0) :
    ∃ K : S.Obj, TVert K.obj X.obj (S.T n) ∧ Support K ((n:ℤ) < ·) := by
  rcases topLine X with e|⟨a, K, i, p, t⟩
  · exact (z (zero_vec e x)).elim
  have s := Good.seq t
  have v : act p x ≠ 0 := by
    intro e
    obtain ⟨w, hw⟩ := s.2.1 (S.oneV a)
    rw [c _ p e, act_zero_apply] at hw
    exact S.oneV_ne a hw.symm
  have : n = a := by
    by_contra ne
    exact v ((line_pure a).zero_vec (by exact_mod_cast ne) (h.grade.act p))
  subst a
  refine ⟨K, t.vert, Support.of_zero_vec ?_⟩
  intro b hb y hy
  apply s.1
  rw [map_zero]
  rcases lt_or_eq_of_le (not_lt.mp hb) with lt|eq
  · exact (c.lower h.grade).zero_vec (not_le.mpr lt) (hy.act i)
  subst b
  obtain ⟨r, e⟩ := c.span h (hy.act i)
  have j := (s.2.2 _).mpr ⟨y, rfl⟩
  rw [e, map_smul] at j
  rw [e, (smul_eq_zero.mp j).resolve_right v, zero_smul]

end Sheet
end OAI.NumberTheory.Transcendence.MixedTate.MT
