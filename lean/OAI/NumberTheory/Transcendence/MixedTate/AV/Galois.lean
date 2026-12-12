module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Galois descent of morphisms

Not restricted to algebraic field extensions.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

variable {k K : Type u} [Field k] [Field K]

namespace OAI.NumberTheory.Transcendence.Fields

variable [Algebra k K] [CharZero k] [IsAlgClosed K]

lemma coeff_zero_of_galois {V : Type*} [AddCommGroup V] [Module k V] [Module K V]
    [IsScalarTower k K V] {ι : Type*} {a : ι → V} (ha : LinearIndependent k a)
    (s : Finset ι) (t : ι → K)
    (h : ∀ σ : K ≃ₐ[k] K, ∑ i ∈ s, σ (t i) • a i = 0) :
    ∀ i ∈ s, t i = 0 := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi] at h
    by_cases ht : t i = 0
    · simp only [ht, map_zero, zero_smul, zero_add] at h
      simpa [ht] using ih t h
    exfalso
    let u j := (t i)⁻¹ * t j
    have hu (σ : K ≃ₐ[k] K) : ∑ j ∈ s, σ (u j) • a j = -a i := by
      apply eq_neg_of_add_eq_zero_right
      simpa [smul_add, Finset.smul_sum, smul_smul, u, ht] using
        congrArg (fun v => σ ((t i)⁻¹) • v) (h σ)
    have fixed (j : ι) (hj : j ∈ s) : ∃ r, algebraMap k K r = u j := by
      apply (fixed_iff k _).mp
      intro τ
      apply sub_eq_zero.mp
      exact ih (fun j => τ (u j) - u j) (fun σ => by
        simp_rw [map_sub, sub_smul, Finset.sum_sub_distrib, hu]
        exact sub_eq_zero.mpr (hu (τ.trans σ))) j hj
    have mem : -a i ∈ Submodule.span k (a '' ↑s) := by
      rw [← hu 1]
      refine Submodule.sum_mem _ fun j hj => ?_
      obtain ⟨r,e⟩ := fixed j hj
      rw [AlgEquiv.one_apply, ← e, algebraMap_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
    exact ha.notMem_span_image (s := ↑s) hi ((Submodule.neg_mem_iff _).mp mem)

open Algebra.TensorProduct

lemma tensor_zero_of_galois {A : Type u} [CommRing A] [Algebra k A]
    (j : K →ₐ[k] A) (x : K ⊗[k] A)
    (h : ∀ σ : K ≃ₐ[k] K, lift (j.comp σ.toAlgHom) (AlgHom.id k A)
      (fun _ _ => Commute.all ..) x = 0) :
    x = 0 := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k K A := .of_algebraMap_eq (fun r => (j.commutes r).symm)
  let b := Module.Free.chooseBasis k A
  let t := (b.baseChange K).repr x
  have e : ∑ i ∈ t.support, t i ⊗ₜ[k] b i = x := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum,
      Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      using (b.baseChange K).linearCombination_repr x
  rw [← e] at h ⊢
  have hc (σ : K ≃ₐ[k] K) : ∑ i ∈ t.support, σ (t i) • b i = 0 := by
    specialize h σ
    simp only [map_sum, lift_tmul] at h
    simp only [Algebra.smul_def]
    exact h
  exact Finset.sum_eq_zero fun i hi => by rw [coeff_zero_of_galois b.linearIndependent _ _ hc i hi,
    TensorProduct.zero_tmul]

end OAI.NumberTheory.Transcendence.Fields

namespace AlgebraicGeometry.Scheme.pt

open Limits

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.IsSeparated]

lemma ext_joint {ι : Type*} {B : ι → Type u} [∀ i, CommRing (B i)]
    (φ : ∀ i, R →+* B i) (hz : ∀ r, (∀ i, φ i r = 0) → r = 0)
    {x y : X.pt R} (h : ∀ i, x.map (φ i) = y.map (φ i)) :
    x = y := by
  let f := equalizer.ι x.hom y.hom
  have : IsIso f := by
    apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [Scheme.Hom.ker_apply]
    apply le_bot_iff.mp
    intro r hr
    change f.appTop r = 0 at hr
    change r = 0
    apply (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of R)).hom).injective
    rw [map_zero]
    apply hz
    intro i
    change ((ΓSpecIso _).hom ≫ CommRingCat.ofHom (φ i)) r = 0
    let e : Sp.map (φ i) ≫ x.hom = _ := congrArg pt.hom (h i)
    have eq : equalizer.lift _ e ≫ f = Spec.map (CommRingCat.ofHom (φ i)) := equalizer.lift_ι ..
    rw [← ΓSpecIso_naturality, ← eq, Hom.comp_appTop, Category.assoc, CommRingCat.comp_apply, hr, map_zero]
  exact pt.ext ((cancel_epi f).mp (equalizer.condition ..))

end AlgebraicGeometry.Scheme.pt

namespace AlgebraicGeometry

variable [Algebra k K] [CharZero k] [IsAlgClosed K]

open Algebra.TensorProduct in
private lemma galois_fiber {R : Type u} [CommRing R] (p : Sp R ⟶ Sp K) :
    ∃ (Z : Scheme.{u}) (l : Z ⟶ Sp K) (r : Z ⟶ Sp R) (g : (K ≃ₐ[k] K) → (Sp R ⟶ Z)),
      IsPullback l r (Sp.map (algebraMap k K)) (p ≫ Sp.map (algebraMap k K)) ∧
      (∀ σ, g σ ≫ l = p ≫ Sp.map σ.toAlgHom.toRingHom) ∧
      (∀ σ, g σ ≫ r = 𝟙 _) ∧
      ∀ {X : Scheme.{u}} [X.IsSeparated] (a b : Z ⟶ X),
        (∀ σ, g σ ≫ a = g σ ≫ b) → a = b := by
  obtain ⟨φ,rfl⟩ : ∃ φ, Sp.map φ = p :=
    ⟨_, congrArg Scheme.pt.hom (Sp.pt_toRingHom ⟨p⟩)⟩
  let := (φ.comp (algebraMap k K)).toAlgebra
  let j : K →ₐ[k] R := ⟨φ, fun _ => rfl⟩
  let G (σ : K ≃ₐ[k] K) := lift (j.comp σ.toAlgHom) (AlgHom.id k R) (fun _ _ => Commute.all ..)
  rw [← Sp.map_comp]
  refine ⟨_,_,_,fun σ => Sp.map (G σ).toRingHom, Sp.pb_tensor k K R, ?_, ?_, ?_⟩
  · intro σ; beta_reduce
    rw [← Sp.map_comp, ← Sp.map_comp]
    have e : (G σ).comp includeLeft = j.comp σ.toAlgHom := lift_comp_includeLeft ..
    exact congrArg Sp.map (congrArg AlgHom.toRingHom e)
  · intro σ; beta_reduce
    rw [← Sp.map_comp, ← Sp.map_id]
    have e : (G σ).comp includeRight = AlgHom.id k R := lift_comp_includeRight _ _ (fun _ _ => Commute.all ..)
    exact congrArg Sp.map (congrArg AlgHom.toRingHom e)
  · intro X _ a b h
    exact congrArg Scheme.pt.hom (Scheme.pt.ext_joint (x := ⟨a⟩) (y := ⟨b⟩)
      (fun σ => (G σ).toRingHom) (OAI.NumberTheory.Transcendence.Fields.tensor_zero_of_galois j)
      (fun σ => Scheme.pt.ext (h σ)))

local notation "β" => Sp.map (algebraMap k K)

omit [Algebra k K] [CharZero k] [IsAlgClosed K] in
lemma effectiveEpi_of_isPullback_field {X X₀ : Scheme.{u}}
    {a : X ⟶ X₀} {p : X ⟶ Sp K} {q : X₀ ⟶ Sp k} {v : Sp K ⟶ Sp k}
    (h : IsPullback a p q v) : EffectiveEpi a := by
  have : Flat v := by infer_instance
  have : Surjective v := ⟨fun x => ⟨default, Subsingleton.elim ..⟩⟩
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have : Surjective a := MorphismProperty.of_isPullback h.flip inferInstance
  have : QuasiCompact a := MorphismProperty.of_isPullback h.flip inferInstance
  infer_instance

theorem exists_desc_galois {X X₀ Y : Scheme.{u}} [Y.IsSeparated]
    {a : X ⟶ X₀} {p : X ⟶ Sp K} {q : X₀ ⟶ Sp k}
    (h : IsPullback a p q β) (f : X ⟶ Y)
    (inv : ∀ σ : K ≃ₐ[k] K, ∃ g : X ⟶ X, g ≫ a = a ∧
      g ≫ p = p ≫ Sp.map σ.toAlgHom.toRingHom ∧ g ≫ f = f) :
    ∃ f₀ : X₀ ⟶ Y, a ≫ f₀ = f := by
  have pair {R : Type u} [CommRing R] (x y : Sp R ⟶ X) (e : x ≫ a = y ≫ a) :
      x ≫ f = y ≫ f := by
    obtain ⟨Z,l,r,d,pb,dl,dr,joint⟩ := galois_fiber (k := k) (x ≫ p)
    obtain ⟨z,za,zp⟩ := h.exists_lift (r ≫ x ≫ a) l
      (by simp [h.w, pb.w])
    have ze : z ≫ f = r ≫ x ≫ f := by
      apply joint
      intro σ
      obtain ⟨g,ga,gp,gf⟩ := inv σ
      have : d σ ≫ z = x ≫ g := by
        apply h.hom_ext
        · simp only [Category.assoc,za,ga]
          rw [← Category.assoc, dr, Category.id_comp]
        · simp [zp,dl,gp]
      rw [← Category.assoc, this, Category.assoc, gf, ← Category.assoc (d σ), dr, Category.id_comp]
    obtain ⟨w,wl,wr⟩ := pb.exists_lift (y ≫ p) (𝟙 _) (by simpa [← h.w] using e.symm =≫ q)
    have : w ≫ z = y := h.hom_ext
      (by rw [Category.assoc, za, ← Category.assoc, wr, Category.id_comp, e])
      (by rw [Category.assoc,zp,wl])
    rw [← this, Category.assoc, ze, ← Category.assoc, wr, Category.id_comp]
  have := effectiveEpi_of_isPullback_field h
  refine ⟨_, EffectiveEpi.fac a f ?_⟩
  intro Z x y e
  apply Scheme.Hom.ext_pt
  intro R _ t
  apply Scheme.pt.ext
  change t.hom ≫ _ = t.hom ≫ _
  rw [← Category.assoc, ← Category.assoc]
  apply pair
  simp [e]

omit [Algebra k K] [CharZero k] [IsAlgClosed K] in
lemma SFT.Cart.effectiveEpi_field
    {v : Sp K ⟶ Sp k} {X : SFT (Sp K)} {X₀ : SFT (Sp k)} (a : Cart v X X₀) :
    EffectiveEpi a.hom :=
  effectiveEpi_of_isPullback_field a.pb

omit [Algebra k K] [CharZero k] [IsAlgClosed K] in
lemma SFT.Cart.Comm.unique_field
    {v : Sp K ⟶ Sp k} {X Y : SFT (Sp K)} {X₀ Y₀ : SFT (Sp k)}
    {a : Cart v X X₀} {b : Cart v Y Y₀} {f : X ⟶ Y} {g g' : X₀ ⟶ Y₀}
    (h : a.Comm b f g) (h' : a.Comm b f g') : g = g' :=
  have := a.effectiveEpi_field
  Hom.ext ((cancel_epi a.hom).mp (h.eq.symm.trans h'.eq))

theorem SFT.Cart.exists_comm_galois
    {X Y : SFT (Sp K)} {X₀ Y₀ : SFT (Sp k)}
    (a : Cart β X X₀) (b : Cart β Y Y₀) (f : X ⟶ Y)
    (h : ∀ σ : K ≃ₐ[k] K, ∃ g : X.X ⟶ X.X, g ≫ a.hom = a.hom ∧
      g ≫ X.π = X.π ≫ Sp.map σ.toAlgHom.toRingHom ∧
      g ≫ f.hom ≫ b.hom = f.hom ≫ b.hom) :
    ∃ f₀ : X₀ ⟶ Y₀, a.Comm b f f₀ := by
  have : Y₀.X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from Y₀.π]; infer_instance⟩
  obtain ⟨j,e⟩ := exists_desc_galois a.pb (f.hom ≫ b.hom) h
  have := a.effectiveEpi_field
  exact ⟨⟨j, (cancel_epi a.hom).mp (by rw [← Category.assoc,e]; simp)⟩,e.symm⟩

end AlgebraicGeometry
