module

public import OAI.NumberTheory.ShaAV.Statement.H1
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Descent of points

Work in one affine chart to reduce to the fixed-element property of the field.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SAV

open AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k]
variable {X : Over (Spec (.of k))}
variable (A : AbVar k)
variable {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- Scheme points inject after field extension. -/
lemma spec_injective (e : K →ₐ[k] L) :
    Function.Injective (fun p : spec k K ⟶ X => specMap e ≫ p) := by
  intro p q hpq
  obtain ⟨R, _, _, i, f, _, rfl⟩ := point_in_patch p
  letI : Unique (spec k K).left := spec_singleton
  letI : Unique (spec k L).left := spec_singleton
  obtain ⟨g, rfl⟩ := lift_spec_patch i q (by
    rintro _ ⟨y, rfl⟩
    let x : (spec k L).left := default
    replace hpq := congrArg (fun z => z.left x) hpq
    simp only [Over.comp_left, Scheme.Hom.comp_apply] at hpq
    rw [Subsingleton.elim y ((specMap e).left x), ← hpq]
    exact Set.mem_range_self _)
  beta_reduce at hpq
  rw [← Category.assoc, ← specMap_comp, ← Category.assoc (specMap e),
    ← specMap_comp] at hpq
  have h := specMap_patch_injective i hpq
  have eq : f = g := AlgHom.ext fun x => e.injective (DFunLike.congr_fun h x)
  rw [eq]

/-- Descend a point if fixed under a family of field endomorphisms with
fixed elements lying in the smaller field. -/
lemma spec_descent_of_fixed (e : K →ₐ[k] L) {ι : Type*} (s : ι → L →ₐ[k] L)
    (hs : ∀ x, (∀ i, s i x = x) → x ∈ Set.range e)
    (p : spec k L ⟶ X) (h : ∀ i, specMap (s i) ≫ p = p) :
    ∃ q : spec k K ⟶ X, specMap e ≫ q = p := by
  obtain ⟨R, _, _, j, f, _, rfl⟩ := point_in_patch p
  have hr : ∀ x, f x ∈ e.range := by
    intro x
    apply hs
    intro i
    specialize h i
    rw [← Category.assoc, ← specMap_comp] at h
    exact DFunLike.congr_fun (specMap_patch_injective j h) x
  let f' := f.codRestrict _ hr
  let e' := AlgEquiv.ofInjective e e.injective
  let g := e'.symm.toAlgHom.comp f'
  have eq : e.comp g = f :=
    AlgHom.ext fun x => congrArg Subtype.val (e'.apply_symm_apply (f' x))
  exact ⟨specMap g ≫ j, by rw [← Category.assoc, ← specMap_comp, eq]⟩

/-- Inclusion into the algebraic closure as a `k`-algebra homomorphism. -/
abbrev toClosure (k K : Type) [Field k] [Field K] [Algebra k K] :
    K →ₐ[k] AlgebraicClosure K :=
  IsScalarTower.toAlgHom _ _ _

lemma galHom_toClosure (σ : GK K) :
    (galHom k σ).comp (toClosure k K) = toClosure k K :=
  AlgHom.ext σ.commutes

lemma Lift.top_toClosure (f : Lift k K L) :
    f.top.comp (toClosure k K) = (toClosure k L).comp f.base :=
  AlgHom.ext f.comm

/-- Galois descent for a point over the algebraic closure. -/
lemma spec_descent [CharZero K] (p : spec k (AlgebraicClosure K) ⟶ X)
    (h : ∀ σ : GK K, specMap (galHom k σ) ≫ p = p) :
    ∃ q : spec k K ⟶ X, specMap (toClosure k K) ≫ q = p :=
  spec_descent_of_fixed _ _ (fun x => (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr) p h

namespace AbVar

lemma map_injective (f : K →ₐ[k] L) : Function.Injective (A.map f) :=
  spec_injective (X := A.sch) f

lemma act_toClosure (σ : GK K) (P) :
    A.act σ (A.map (toClosure k K) P) = A.map (toClosure k K) P := by
  rw [act, ← map_comp, galHom_toClosure]

lemma map_toClosure (f : Lift k K L) (P) :
    A.map f.top (A.map (toClosure k K) P) =
      A.map (toClosure k L) (A.map f.base P) := by
  rw [← map_comp, f.top_toClosure, map_comp]

lemma descent [CharZero K] (P) (h : ∀ σ : GK K, A.act σ P = P) :
    ∃ Q, A.map (toClosure k K) Q = P :=
  spec_descent (X := A.sch) P h

lemma d_eq_zero_iff [CharZero K] (P) :
    A.d K P = 0 ↔ ∃ Q, A.map (toClosure k K) Q = P := by
  constructor
  · intro h
    apply A.descent
    intro σ
    exact sub_eq_zero.mp (congrArg (fun z => z.val σ) h)
  · rintro ⟨Q, rfl⟩
    apply Subtype.ext; funext σ
    exact sub_eq_zero.mpr (A.act_toClosure σ Q)

end AbVar

end SAV
