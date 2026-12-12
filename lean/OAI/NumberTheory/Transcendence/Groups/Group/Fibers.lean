module

public import OAI.NumberTheory.Transcendence.Groups.Group.Descent
public import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Pi
import OAI.NumberTheory.Transcendence.Groups.Affine.CartierTest
import OAI.NumberTheory.Transcendence.Shared.Smooth
import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-!
# Fibers of surjections of algebraic groups

* The coordinate algebra of the fiber product is the tensor product when
  one leg is smooth.
* For a surjection of algebraic groups, this computes the self-tensor product
  as the coordinates on the product with the kernel.
* In particular, a surjection with finite kernel is finite étale.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open TensorProduct

section Tensor

/- Nullstellensatz helper towards the fiber product assertion. -/

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℂ R] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]
  [Algebra R A] [Algebra R B] [Algebra A C]
  [IsScalarTower ℂ R A] [IsScalarTower ℂ R B] [IsScalarTower ℂ A C]

local notation "incl" => IsScalarTower.toAlgHom ℂ A C

private theorem exists_tensor_equiv [Algebra.FiniteType ℂ A] [IsReduced A]
    [Algebra.Smooth R B]
    (j : B →ₐ[ℂ] C)
    (hs : ∀ r : R, algebraMap A C (algebraMap R A r) = j (algebraMap R B r))
    (hgen : (incl).range ⊔ j.range = ⊤)
    (hpts : ∀ (p : A →ₐ[ℂ] ℂ) (q : B →ₐ[ℂ] ℂ),
      (∀ r : R, p (algebraMap R A r) = q (algebraMap R B r)) →
      ∃ u : C →ₐ[ℂ] ℂ, u.comp incl = p ∧ u.comp j = q) :
    ∃ e : (A ⊗[R] B) ≃ₐ[A] C, ∀ a b, e (a ⊗ₜ b) = incl a * j b := by
  have : Algebra.FiniteType ℂ (A ⊗[R] B) :=
    .trans (S := A) inferInstance inferInstance
  have := isReduced_of_smooth A (A ⊗[R] B)
  let : Algebra R C := ((algebraMap A C).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A C := .of_algebraMap_eq' rfl
  let j' : B →ₐ[R] C := { j with commutes' := fun r => (hs r).symm }
  let E : (A ⊗[R] B) →ₐ[A] C :=
    Algebra.TensorProduct.lift (Algebra.ofId A C) j' (fun _ _ => Commute.all ..)
  have ht (a : A) (b : B) : E (a ⊗ₜ b) = incl a * j b :=
    Algebra.TensorProduct.lift_tmul (Algebra.ofId A C) j' _ _ _
  have hi : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply eq_zero_of_forall_algHom ℂ ℂ
    intro v
    let iL : A →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeLeft
    let iR : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
    obtain ⟨u,hL,hR⟩ := hpts (v.comp (iL.restrictScalars ℂ)) (v.comp (iR.restrictScalars ℂ))
      (fun r => congrArg v ((iL.commutes r).trans (iR.commutes r).symm))
    suffices ∀ t, u (E t) = v t by rw [← this, hx, map_zero]
    intro t
    induction t with
    | add _ _ h h' => rw [map_add, map_add, h, h', map_add]
    | tmul a b =>
      rw [ht, map_mul]
      have h₁ : u (incl a) = v (a ⊗ₜ 1) := DFunLike.congr_fun hL a
      have h₂ : u (j b) = v (1 ⊗ₜ b) := DFunLike.congr_fun hR b
      rw [h₁,h₂,← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have he : Function.Surjective E := by
    change Function.Surjective (E.restrictScalars ℂ)
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen]
    apply sup_le
    · rintro _ ⟨a,rfl⟩
      exact ⟨a ⊗ₜ 1, (ht a 1).trans (by rw [map_one,mul_one]; rfl)⟩
    · rintro _ ⟨b,rfl⟩
      exact ⟨1 ⊗ₜ b, (ht 1 b).trans (by rw [map_one,one_mul]; rfl)⟩
  exact ⟨AlgEquiv.ofBijective E ⟨hi,he⟩, ht⟩

end Tensor

variable {X Y : Type} [Preaffine X] [Preaffine Y]

/-- Coordinates on a fiber product W of X and Y over Z when Y is smooth
over Z. W need only have the induced structure with image the pointwise fiber
product. -/
theorem tensor_coords_of_fiber_product [Affine X] [Affine Y]
    {Z W : Type} [Preaffine Z] [Preaffine W] [ZSeparated Z]
    {f : X → Z} {g : Y → Z}
    {a : W → X} {b : W → Y}
    (hf : Regular f) (hg : Regular g) (ha : Regular a) (hb : Regular b)
    (hi : ZInducing (fun w => (a w, b w)))
    (hc : ∀ w, f (a w) = g (b w))
    (hs : ∀ x y, f x = g y → ∃ w, a w = x ∧ b w = y)
    (hy : hg.pull.toRingHom.Smooth) :
    letI := hf.pullAlgebra
    letI := hg.pullAlgebra
    letI := ha.pullAlgebra
    ∃ e : (coords X ⊗[coords Z] coords Y) ≃ₐ[coords X] coords W,
      ∀ p q, e (p ⊗ₜ q) = ha.pull p * hb.pull q := by
  let := hf.pullAlgebra
  let := hg.pullAlgebra
  let := ha.pullAlgebra
  have := hf.pullAlgebra_tower
  have := hg.pullAlgebra_tower
  have := ha.pullAlgebra_tower
  have : Algebra.Smooth (coords Z) (coords Y) := hy
  refine exists_tensor_equiv (R := coords Z) (A := coords X) hb.pull ?_ ?_ ?_
  · exact fun r => Subtype.ext (funext fun w => congrArg r.val (hc w))
  · change (hi.regular.pull.comp regular_fst.pull).range ⊔
      (hi.regular.pull.comp regular_snd.pull).range = _
    rw [AlgHom.range_comp, AlgHom.range_comp, ← Algebra.map_sup, sup_range_pull_prod,
      Algebra.map_top, AlgHom.range_eq_top]
    exact hi.surjective_pull
  · intro p q h
    obtain ⟨x,rfl⟩ := point_surjective p
    obtain ⟨y,rfl⟩ := point_surjective q
    have : point (f x) = point (g y) := AlgHom.ext h
    obtain ⟨w,rfl,rfl⟩ := hs x y (point_injective this)
    exact ⟨point w, rfl, rfl⟩

/-! ## Finite source and products -/

theorem regular_of_finite [Affine X] [Finite X] (f : X → Y) : Regular f :=
  regular_of_local fun x => ⟨{x}, zClosed_compl_iff.mp (zClosed_of_finite (Set.toFinite _)), rfl,
    (regular_const (y := f x)).congr fun y =>
      congrArg f (Set.mem_singleton_iff.mp y.prop).symm⟩

theorem coords_of_finite (X : Type) [Preaffine X] [Affine X] [Finite X] :
    coords X = ⊤ :=
  top_unique fun f _ => regular_iff.mp (regular_of_finite f)

theorem etale_coords_of_finite (X : Type) [Preaffine X] [Affine X] [Finite X] :
    Algebra.Etale ℂ (coords X) := by
  have : Algebra.FormallyEtale ℂ (X → ℂ) :=
    (Algebra.FormallyEtale.pi_iff (fun _ : X => ℂ)).mpr fun _ => inferInstance
  let e := AlgEquiv.ofBijective (coords X).val
      ⟨Subtype.val_injective, fun f => ⟨⟨f,regular_iff.mp (regular_of_finite f)⟩,rfl⟩⟩
  exact ⟨.of_equiv e.symm, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

variable (X Y) in
theorem product_finite_etale [Affine Y] [Finite Y] :
    letI := (regular_fst (X := X) (Y := Y)).pullAlgebra
    Module.Finite (coords X) (coords (X × Y)) ∧ Algebra.Etale (coords X) (coords (X × Y)) := by
  let := (regular_fst (X := X) (Y := Y)).pullAlgebra
  let e : (coords X ⊗[ℂ] coords Y) ≃ₐ[coords X] coords (X × Y) :=
    { (tensorCoordsEquiv X Y).toRingEquiv with
      commutes' := by
        intro p
        change tensorCoordsEquiv X Y (algebraMap (coords X) _ p) = _
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          tensorCoordsEquiv_tmul, map_one, mul_one]
        rfl }
  have : Module.Finite ℂ (coords Y) := by infer_instance
  have := etale_coords_of_finite Y
  exact ⟨.equiv e.toLinearEquiv, .of_equiv (A := coords X ⊗[ℂ] coords Y) e⟩

/-! ## Group case -/

variable [Group X] [Group Y] [RegularMul X] [RegularMul Y] [RegularInv X]
  [Affine X] [Affine Y]

/-- Self fiber product of a surjection agrees with product with the kernel,
also on the level of coordinate rings. -/
theorem Regular.tensor_self_equiv_of_surjective {f : X →* Y} (hf : Regular f)
    (hs : Function.Surjective f) :
    letI := hf.pullAlgebra
    letI := (regular_fst (X := X) (Y := f.ker)).pullAlgebra
    ∃ e : (coords X ⊗[coords Y] coords X) ≃ₐ[coords X] coords (X × f.ker),
      ∀ p q x k, (e (p ⊗ₜ q)).val (x, k) = p.val x * q.val (x * k.val) := by
  let := hf.pullAlgebra
  let := (regular_fst (X := X) (Y := f.ker)).pullAlgebra
  let b (w : X × f.ker) := w.1 * w.2.val
  have hb : Regular b := regular_fst.mul (regular_subtype_val.comp regular_snd)
  have hi : ZInducing (fun w => (w.1, b w)) :=
    (zInducing_id.prodMap (show ZInducing (Subtype.val : f.ker → X) from
      zInducing_subtype_val)).of_factors
      (regular_fst.prodMk hb)
      (regular_fst.prodMk (regular_fst.inv.mul regular_snd))
      (fun _ => Prod.ext rfl (inv_mul_cancel_left ..))
  have hc (w : X × f.ker) : f w.1 = f (b w) := by
    unfold b
    rw [map_mul, show f w.2.val = 1 from w.2.prop, mul_one]
  have hp (x x' : X) (e : f x = f x') : ∃ w, w.1 = x ∧ b w = x' := by
    have he : x⁻¹ * x' ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
    exact ⟨⟨x, _, he⟩, rfl, mul_inv_cancel_left ..⟩
  obtain ⟨e,he⟩ := tensor_coords_of_fiber_product hf hf regular_fst hb hi hc hp
    (hf.smooth_of_surjective hs)
  exact ⟨e, fun p q x k => by rw [he]; rfl⟩

private theorem descend_finite_etale
    (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (h : (algebraMap R S).FaithfullyFlat)
    {C : Type} [CommRing C] [Algebra S C]
    (he : Module.Finite S C ∧ Algebra.Etale S C)
    (e : (S ⊗[R] S) ≃ₐ[S] C) :
    (algebraMap R S).Finite ∧ (algebraMap R S).Etale := by
  obtain ⟨_,_⟩ := he
  constructor
  · exact RingHom.Finite.codescendsAlong_faithfullyFlat.algebraMap_tensorProduct _ _ _ _ h
      (RingHom.finite_algebraMap.mpr (.equiv e.symm.toLinearEquiv))
  · exact RingHom.Etale.codescendsAlong_faithfullyFlat.algebraMap_tensorProduct _ _ _ _ h
      (RingHom.etale_algebraMap.mpr (.of_equiv e.symm))

theorem Regular.finite_etale_of_finite_ker {f : X →* Y} (hf : Regular f)
    (hs : Function.Surjective f) (hfin : Finite f.ker) :
    hf.pull.toRingHom.Finite ∧ hf.pull.toRingHom.Etale := by
  let := hf.pullAlgebra
  let := (regular_fst (X := X) (Y := f.ker)).pullAlgebra
  have := hf.zClosed_ker.affine_subgroup
  obtain ⟨e,-⟩ := hf.tensor_self_equiv_of_surjective hs
  exact descend_finite_etale (coords Y) (coords X) (hf.faithfullyFlat_of_surjective hs)
    (C := coords (X × f.ker)) (product_finite_etale X f.ker) e

end OAI.NumberTheory.Transcendence.Groups
