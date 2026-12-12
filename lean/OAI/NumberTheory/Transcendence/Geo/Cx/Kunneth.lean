module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Pairing
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.DirectSum.Basis

/-!
# The Künneth property of a pairing

`p.Kunneth R` says that a pairing is R-bilinear and induces
an isomorphism of the graded tensor of the source cohomologies
onto target cohomology.

We provide a graded tensor module API (`GrTensor`: abbrev
of the direct sum over the *left* degree), separately to permit
reuse at chain level. `GrTensor.mk R h x y` is the pure tensor
of x,y indexed by h : i+j=k. For equalities on arbitrary z try
`induction z using GrTensor.induction_on <;> simp_all`.
-/

@[expose] public section
noncomputable section

open Function
open scoped TensorProduct DirectSum
universe u v w u' v' w'
namespace OAI.NumberTheory.Transcendence.Cx

variable {i j k : ℤ}

/-- Degree k of the tensor of graded R-modules. -/
abbrev GrTensor (R : Type*) [CommRing R]
    (A : ℤ → AddCommGrpCat.{u}) (B : ℤ → AddCommGrpCat.{v})
    [∀ i, Module R (A i)] [∀ j, Module R (B j)] (k : ℤ) :=
  ⨁ i, A i ⊗[R] B (k - i)

namespace GrTensor

variable (R : Type*) [CommRing R]
  {A : ℤ → AddCommGrpCat.{u}} {B : ℤ → AddCommGrpCat.{v}}
  [∀ i, Module R (A i)] [∀ j, Module R (B j)]

def ι (h : i+j=k) : (A i ⊗[R] B j) →ₗ[R] GrTensor R A B k := by
  obtain rfl : j = k - i := by omega
  exact DirectSum.lof R _ (fun i => A i ⊗[R] B (k-i)) i

def π (h : i+j=k) : GrTensor R A B k →ₗ[R] (A i ⊗[R] B j) := by
  obtain rfl : j = k - i := by omega
  exact DirectSum.component R _ _ i

lemma ι_eq (h : i + (k-i) = k) :
    (ι R h : _ →ₗ[R] GrTensor R A B k) = DirectSum.lof R _ (fun i => A i ⊗[R] B (k-i)) i := rfl

lemma π_eq (h : i + (k-i) = k) :
    (π R h : GrTensor R A B k →ₗ[R] _) = DirectSum.component R _ _ i := rfl

@[simp] lemma π_ι (h : i+j=k) (x : A i ⊗[R] B j) : π R h (ι R h x) = x := by
  obtain rfl : j = k - i := by omega
  simp [π_eq, ι_eq]

lemma π_ι_ne {i' j'} (h : i+j=k) (h' : i'+j'=k) (ne : i ≠ i') (x : A i' ⊗[R] B j') :
    π R h (ι R h' x) = 0 := by
  obtain rfl : j = k - i := by omega
  obtain rfl : j' = k - i' := by omega
  rw [π_eq, ι_eq, DirectSum.component.of]
  exact dite_eq_right ne.symm

lemma ext {x y : GrTensor R A B k} (h : ∀ i j (e : i+j=k), π R e x = π R e y) :
    x = y := by
  apply DirectSum.ext_component R
  intro i
  exact h i (k-i) (by omega)

/-- Pure tensor. -/
def mk (h : i+j=k) : A i →ₗ[R] B j →ₗ[R] GrTensor R A B k :=
  (TensorProduct.mk R _ _).compr₂ (ι R h)

lemma mk_eq (h : i+j=k) (x : A i) (y : B j) :
    mk R h x y = ι R h (x ⊗ₜ[R] y) := rfl

@[simp] lemma π_mk (h : i+j=k) (x : A i) (y : B j) : π R h (mk R h x y) = x ⊗ₜ[R] y :=
  π_ι ..

variable {R}

@[elab_as_elim] lemma induction_on {motive : GrTensor R A B k → Prop}
    (z : GrTensor R A B k) (zero : motive 0)
    (mk : ∀ i j (h : i+j=k) (x : A i) (y : B j), motive (mk R h x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  refine DirectSum.induction_on z zero ?_ add
  intro i t
  induction t with
  | tmul x y => exact mk i (k-i) (by omega) x y
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

section
variable {M : Type*} [AddCommGroup M]

variable (R) in
def liftAdd
    (f : ∀ {i j : ℤ}, i+j=k → A i →+ B j →+ M)
    (hf : ∀ {i j : ℤ} (h : i+j=k) (r : R) x y, f h (r • x) y = f h x (r • y)) :
    GrTensor R A B k →+ M :=
  DirectSum.toAddMonoid fun i =>
    TensorProduct.liftAddHom (f (show i+(k-i)=k by omega)) (hf _)

@[simp] lemma liftAdd_mk (f : ∀ {i j : ℤ}, i+j=k → A i →+ B j →+ M)
    (hf) (h : i+j=k) (x : A i) (y : B j) :
    liftAdd R f hf (mk R h x y) = f h x y := by
  obtain rfl : j = k - i := by omega
  simp [liftAdd, mk_eq, ι_eq, DirectSum.lof_eq_of]

variable [Module R M]

def lift (f : ∀ {i j : ℤ}, i+j=k → A i →ₗ[R] B j →ₗ[R] M) :
    GrTensor R A B k →ₗ[R] M :=
  DirectSum.toModule R _ _ fun i =>
    TensorProduct.lift (f (show i+(k-i)=k by omega))

@[simp] lemma lift_mk (f : ∀ {i j : ℤ}, i+j=k → A i →ₗ[R] B j →ₗ[R] M)
    (h : i+j=k) (x : A i) (y : B j) :
    lift f (mk R h x y) = f h x y := by
  obtain rfl : j = k - i := by omega
  rw [lift, mk_eq, ι_eq, DirectSum.toModule_lof, TensorProduct.lift.tmul]

lemma lhom_ext {f g : GrTensor R A B k →ₗ[R] M}
    (h : ∀ i j (e : i+j=k) x y, f (mk R e x y) = g (mk R e x y)) : f = g := by
  apply LinearMap.ext; intro z; induction z using induction_on <;> simp_all

end

section
variable {C : ℤ → AddCommGrpCat.{u'}} {D : ℤ → AddCommGrpCat.{v'}}
  [∀ i, Module R (C i)] [∀ j, Module R (D j)]

def map (f : ∀ i, A i →ₗ[R] C i) (g : ∀ j, B j →ₗ[R] D j) (k : ℤ) :
    GrTensor R A B k →ₗ[R] GrTensor R C D k :=
  DirectSum.lmap fun i => TensorProduct.map (f i) (g (k-i))

section
variable (f : ∀ i, A i →ₗ[R] C i) (g : ∀ j, B j →ₗ[R] D j)

@[simp] lemma map_ι (h : i+j=k) (x : A i ⊗[R] B j) :
    map f g k (ι R h x) = ι R h (TensorProduct.map (f i) (g j) x) := by
  obtain rfl : j = k - i := by omega
  rw [map, ι_eq, ι_eq, DirectSum.lmap_lof]

@[simp] lemma map_mk (h : i+j=k) (x : A i) (y : B j) :
    map f g k (mk R h x y) = mk R h (f i x) (g j y) := by simp [mk_eq]

@[simp] lemma π_map (h : i+j=k) (z : GrTensor R A B k) :
    π R h (map f g k z) = TensorProduct.map (f i) (g j) (π R h z) := by
  obtain rfl : j = k - i := by omega
  rfl

end

def congr (f : ∀ i, A i ≃ₗ[R] C i) (g : ∀ j, B j ≃ₗ[R] D j) (k : ℤ) :
    GrTensor R A B k ≃ₗ[R] GrTensor R C D k :=
  DirectSum.congrLinearEquiv fun i => TensorProduct.congr (f i) (g (k-i))

lemma congr_apply (f : ∀ i, A i ≃ₗ[R] C i) (g : ∀ j, B j ≃ₗ[R] D j)
    (z : GrTensor R A B k) :
    congr f g k z = map (fun i => (f i).toLinearMap) (fun j => (g j).toLinearMap) k z := rfl

@[simp] lemma congr_mk (f : ∀ i, A i ≃ₗ[R] C i) (g : ∀ j, B j ≃ₗ[R] D j)
    (h : i+j=k) (x : A i) (y : B j) :
    congr f g k (mk R h x y) = mk R h (f i x) (g j y) := by
  rw [congr_apply, map_mk]; rfl

lemma map_bijective {f : ∀ i, A i →ₗ[R] C i} {g : ∀ j, B j →ₗ[R] D j}
    (hf : ∀ i, Bijective (f i)) (hg : ∀ j, Bijective (g j)) (k : ℤ) :
    Bijective (map f g k) :=
  (congr (fun i => LinearEquiv.ofBijective _ (hf i))
    (fun j => LinearEquiv.ofBijective _ (hg j)) k).bijective

end

section

variable (R)

/-- Koszul braiding. -/
def braid (k : ℤ) : GrTensor R A B k →ₗ[R] GrTensor R B A k :=
  lift fun {i j} h => sign (i*j) • (mk R ((add_comm j i).trans h)).flip

@[simp] lemma braid_mk (h : i+j=k) (x : A i) (y : B j) :
    braid R k (mk R h x y) = sign (i*j) • mk R (by omega) y x := by
  simp [braid]

@[simp] lemma braid_braid (z : GrTensor R A B k) :
    braid R k (braid R k z) = z := by
  induction z using induction_on with
  | zero => simp
  | add => simp_all
  | mk i j h => simp [mul_comm i j]

lemma braid_bijective (k : ℤ) :
    Bijective (braid R k : GrTensor R A B k →ₗ[R] _) :=
  ⟨LeftInverse.injective (braid_braid R), RightInverse.surjective (braid_braid R)⟩

end

lemma subsingleton_of_vanish
    (h : ∀ i j, i+j=k → Subsingleton (A i ⊗[R] B j)) :
    Subsingleton (GrTensor R A B k) :=
  ⟨fun _ _ => ext R fun i j e => (h i j e).elim ..⟩

lemma ι_bijective (h : i+j=k)
    (hv : ∀ i' j', i'+j'=k → i' ≠ i → Subsingleton (A i' ⊗[R] B j')) :
    Bijective (ι R h : _ →ₗ[R] GrTensor R A B k) := by
  refine ⟨LeftInverse.injective (π_ι R h), fun z => ⟨π R h z, ext R ?_⟩⟩
  intro i' j' e
  by_cases he : i' = i
  · subst i'
    obtain rfl : j' = j := by omega
    rw [π_ι]
  · exact (hv _ _ e he).elim ..

open Module

variable {I J : ℤ → Type*}

def basis (a : ∀ i, Basis (I i) R (A i)) (b : ∀ j, Basis (J j) R (B j)) (k : ℤ) :
    Basis (Σ i, I i × J (k-i)) R (GrTensor R A B k) :=
  DFinsupp.basis fun i => (a i).tensorProduct (b (k-i))

variable (a : ∀ i, Basis (I i) R (A i)) (b : ∀ j, Basis (J j) R (B j))

lemma basis_repr (z : GrTensor R A B k) (i : ℤ) (p : I i × J (k-i)) :
    (basis a b k).repr z ⟨i, p⟩ =
      ((a i).tensorProduct (b (k-i))).repr (π R (by omega) z) p := rfl

@[simp] lemma basis_apply (k i : ℤ) (p : I i) (q : J (k-i)) :
    basis a b k ⟨i, p, q⟩ = mk R (by omega) (a i p) (b (k-i) q) := by
  classical
  apply (basis a b k).repr.injective
  rw [Basis.repr_self]
  ext ⟨i', r⟩
  rw [basis_repr]
  by_cases h : i' = i
  · subst i'
    rw [π_mk, ← Basis.tensorProduct_apply, Basis.repr_self]
    simp [Finsupp.single_apply]
  · rw [mk_eq, π_ι_ne _ _ _ h]
    simp [Ne.symm h]

end GrTensor

abbrev Htensor (R : Type*) [CommRing R] (X : Cx) (Y : Cx) [X.Scalar R] [Y.Scalar R] :=
  GrTensor R X.H Y.H

namespace Pairing

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}

section
variable {R : Type*} [CommRing R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

/-- Künneth map. -/
def kunnethMap (p : Pairing X Y Z) (hp : p.Bilinear R) (k : ℤ) :
    Htensor R X Y k →ₗ[R] Z.H k :=
  GrTensor.lift (p.HLinear hp)

@[simp] lemma kunnethMap_mk (p : Pairing X Y Z) (hp : p.Bilinear R)
    (h : i+j=k) (x : X.H i) (y : Y.H j) :
    p.kunnethMap hp k (GrTensor.mk R h x y) = p.H h x y := by
  rw [kunnethMap, GrTensor.lift_mk, HLinear_apply]

lemma kunnethMap_flip (p : Pairing X Y Z) (hp : p.Bilinear R) (k : ℤ) :
    p.flip.kunnethMap hp.flip k = p.kunnethMap hp k ∘ₗ GrTensor.braid R k := by
  apply GrTensor.lhom_ext; intros; simp

end

/-- Künneth isomorphism property. -/
structure Kunneth (p : Pairing X Y Z) (R : Type*)
    [CommRing R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R] : Prop where
  bilinear : p.Bilinear R
  bijective : ∀ k, Bijective (p.kunnethMap bilinear k)

variable {R : Type*} [CommRing R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
  {p : Pairing X Y Z}

namespace Kunneth

variable (m : p.Kunneth R)

def equiv (m : p.Kunneth R) (k : ℤ) : Htensor R X Y k ≃ₗ[R] Z.H k :=
  LinearEquiv.ofBijective _ (m.bijective k)

lemma equiv_apply (z : Htensor R X Y k) : m.equiv k z = p.kunnethMap m.bilinear k z := rfl

@[simp] lemma equiv_mk (h : i+j=k) (x : X.H i) (y : Y.H j) :
    m.equiv k (GrTensor.mk R h x y) = p.H h x y := kunnethMap_mk ..

@[simp] lemma equiv_symm_H (h : i+j=k) (x : X.H i) (y : Y.H j) :
    (m.equiv k).symm (p.H h x y) = GrTensor.mk R h x y :=
  (m.equiv k).injective (by simp)

include m in
lemma flip : p.flip.Kunneth R := by
  refine ⟨m.bilinear.flip, fun k => ?_⟩
  rw [kunnethMap_flip p m.bilinear]
  exact (m.bijective k).comp (GrTensor.braid_bijective R k)

include m in
@[elab_as_elim] lemma induction_on {motive : Z.H k → Prop} (z : Z.H k)
    (zero : motive 0)
    (cup : ∀ i j (h : i+j=k) x y, motive (p.H h x y))
    (add : ∀ a b, motive a → motive b → motive (a + b)) :
    motive z := by
  obtain ⟨z, rfl⟩ := (m.equiv k).surjective z
  induction z using GrTensor.induction_on with
  | zero => simpa
  | mk => rw [equiv_mk]; apply cup
  | add _ _ ih ih' => rw [map_add]; exact add _ _ ih ih'

include m in
lemma ext {M : Type*} [AddCommGroup M] {f g : Z.H k →+ M}
    (h : ∀ i j (e : i+j=k) x y, f (p.H e x y) = g (p.H e x y)) : f = g := by
  ext z; induction z using m.induction_on <;> simp_all

open Module
variable {I J : ℤ → Type*}

/-- Basis of target cohomology obtained by cupping basis elements. -/
def basis (m : p.Kunneth R)
    (a : ∀ i, Basis (I i) R (X.H i)) (b : ∀ j, Basis (J j) R (Y.H j)) (k : ℤ) :
    Basis (Σ i, I i × J (k-i)) R (Z.H k) :=
  (GrTensor.basis a b k).map (m.equiv k)

@[simp] lemma basis_apply
    (a : ∀ i, Basis (I i) R (X.H i)) (b : ∀ j, Basis (J j) R (Y.H j))
    (k i : ℤ) (x : I i) (y : J (k-i)) :
    m.basis a b k ⟨i, x, y⟩ = p.H (by omega) (a i x) (b (k-i) y) := by simp [basis]

lemma of_basis (hp : p.Bilinear R)
    (a : ∀ i, Basis (I i) R (X.H i)) (b : ∀ j, Basis (J j) R (Y.H j))
    (c : ∀ k, Basis (Σ i, I i × J (k-i)) R (Z.H k))
    (hc : ∀ k i x y, c k ⟨i, x, y⟩ = p.H (by omega) (a i x) (b (k-i) y)) :
    p.Kunneth R := by
  refine ⟨hp, fun k => ?_⟩
  have eq : p.kunnethMap hp k =
      ((GrTensor.basis a b k).equiv (c k) (Equiv.refl _)).toLinearMap := by
    apply (GrTensor.basis a b k).ext
    rintro ⟨i, x, y⟩
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply, hc,
      GrTensor.basis_apply, kunnethMap_mk]
  rw [eq]
  exact LinearEquiv.bijective _

end Kunneth

@[simp] lemma flip_kunneth_iff : p.flip.Kunneth R ↔ p.Kunneth R :=
  ⟨fun h => p.flip_flip ▸ h.flip, Kunneth.flip⟩

/-- Single component of Künneth map. -/
def kunnethPiece (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k) :
    X.H i ⊗[R] Y.H j →ₗ[R] Z.H k := TensorProduct.lift (p.HLinear hp h)

@[simp] lemma kunnethPiece_tmul (hp : p.Bilinear R) (h : i+j=k) (x : X.H i) (y : Y.H j) :
    p.kunnethPiece hp h (x ⊗ₜ[R] y) = p.H h x y :=
  TensorProduct.lift.tmul ..

lemma kunnethMap_comp_ι (hp : p.Bilinear R) (h : i+j=k) :
    p.kunnethMap hp k ∘ₗ GrTensor.ι R h = p.kunnethPiece hp h := by
  apply LinearMap.ext; intro z
  induction z using TensorProduct.inductionOn <;> simp_all [← GrTensor.mk_eq]

@[simp] lemma kunnethMap_ι (hp : p.Bilinear R) (h : i+j=k) (z : X.H i ⊗[R] Y.H j) :
    p.kunnethMap hp k (GrTensor.ι R h z) = p.kunnethPiece hp h z :=
  LinearMap.congr_fun (kunnethMap_comp_ι hp h) z

lemma Kunneth.kunnethPiece_injective (m : p.Kunneth R) (h : i+j=k) :
    Injective (p.kunnethPiece m.bilinear h) := by
  rw [← kunnethMap_comp_ι]
  exact (m.bijective k).1.comp (LeftInverse.injective (GrTensor.π_ι R h))

lemma kunnethPiece_bijective_iff (hp : p.Bilinear R) (h : i+j=k)
    (van : ∀ i' j', i'+j'=k → i' ≠ i → Subsingleton (X.H i' ⊗[R] Y.H j')) :
    Bijective (p.kunnethPiece hp h) ↔ Bijective (p.kunnethMap hp k) := by
  rw [← kunnethMap_comp_ι]
  exact Bijective.of_comp_iff (p.kunnethMap hp k) (GrTensor.ι_bijective h van)

lemma Kunneth.kunnethPiece_bijective (m : p.Kunneth R) (h : i+j=k)
    (van : ∀ i' j', i'+j'=k → i' ≠ i → Subsingleton (X.H i' ⊗[R] Y.H j')) :
    Bijective (p.kunnethPiece m.bilinear h) :=
  (kunnethPiece_bijective_iff _ h van).mpr (m.bijective k)

lemma Kunneth.vanish (m : p.Kunneth R)
    (van : ∀ i j, i+j=k → Subsingleton (X.H i ⊗[R] Y.H j)) :
    Subsingleton (Z.H k) := by
  have := GrTensor.subsingleton_of_vanish van
  exact (m.equiv k).symm.injective.subsingleton

lemma kunneth_iff_concentrated_left (hp : p.Bilinear R)
    (van : ∀ i', i' ≠ i → Subsingleton (X.H i')) :
    p.Kunneth R ↔ ∀ j k (h : i+j=k), Bijective (p.kunnethPiece hp h) := by
  have test : ∀ j k (h : i+j=k),
      Bijective (p.kunnethPiece hp h) ↔ Bijective (p.kunnethMap hp k) := by
    intro j k h
    refine kunnethPiece_bijective_iff _ _ ?_
    intro i' j' _ ne
    have := van i' ne
    infer_instance
  simp only [test]
  exact ⟨fun m _ k _ => m.bijective k, fun f => ⟨hp, fun k => f (k-i) k (by omega)⟩⟩

lemma kunneth_iff_concentrated_right (hp : p.Bilinear R)
    (van : ∀ j', j' ≠ j → Subsingleton (Y.H j')) :
    p.Kunneth R ↔ ∀ i k (h : i+j=k), Bijective (p.kunnethPiece hp h) := by
  have test : ∀ i k (h : i+j=k),
      Bijective (p.kunnethPiece hp h) ↔ Bijective (p.kunnethMap hp k) := by
    intro i k h
    refine kunnethPiece_bijective_iff _ _ ?_
    intro i' j' e ne
    have := van j' (by omega)
    infer_instance
  simp only [test]
  exact ⟨fun m _ k _ => m.bijective k, fun f => ⟨hp, fun k => f (k-j) k (by omega)⟩⟩

lemma kunneth_iff_concentrated (hp : p.Bilinear R) (h : i+j=k)
    (van : ∀ i', i' ≠ i → Subsingleton (X.H i'))
    (wan : ∀ j', j' ≠ j → Subsingleton (Y.H j')) :
    p.Kunneth R ↔ Bijective (p.kunnethPiece hp h) ∧ ∀ k', k' ≠ k → Subsingleton (Z.H k') := by
  constructor
  · intro m
    refine ⟨(kunneth_iff_concentrated_left hp van).mp m _ _ h, ?_⟩
    intro k' ne
    apply m.vanish
    intro i' j' h'
    by_cases he : i' = i
    · have := wan j' (by omega)
      infer_instance
    · have := van i' he
      infer_instance
  · rintro ⟨bij, van'⟩
    rw [kunneth_iff_concentrated_left hp van]
    intro j' k' h'
    by_cases he : j' = j
    · subst j'
      obtain rfl : k' = k := by omega
      exact bij
    · have := wan j' he
      have := van' k' (by omega)
      exact ⟨fun _ => by intros; apply Subsingleton.elim, fun _ => ⟨0, Subsingleton.elim ..⟩⟩

lemma kunnethPiece_bijective_iff_left (hp : p.Bilinear R)
    (e : R ≃ₗ[R] X.H i) (h : i+j=k) :
    Bijective (p.kunnethPiece hp h) ↔ Bijective (p.H h (e 1)) := by
  let s := (TensorProduct.lid R (Y.H j)).symm.trans (e.rTensor (Y.H j))
  have : (p.H h (e 1) : _ → _) = p.kunnethPiece hp h ∘ s := by
    funext y; simp [s]
  rw [this, Bijective.of_comp_iff _ s.bijective]

lemma kunnethPiece_bijective_iff_right (hp : p.Bilinear R)
    (e : R ≃ₗ[R] Y.H j) (h : i+j=k) :
    Bijective (p.kunnethPiece hp h) ↔ Bijective (fun x => p.H h x (e 1)) := by
  let s := (TensorProduct.rid R (X.H i)).symm.trans (e.lTensor (X.H i))
  have : (fun x => p.H h x (e 1)) = p.kunnethPiece hp h ∘ s := by
    funext x; simp [s]
  rw [this, Bijective.of_comp_iff _ s.bijective]

lemma kunneth_iff_acyclic_left (hp : p.Bilinear R) (van : X.Acyclic) :
    p.Kunneth R ↔ Z.Acyclic := by
  have : ∀ k, Subsingleton (Htensor R X Y k) := fun k =>
    GrTensor.subsingleton_of_vanish fun i _ _ => by have := van i; infer_instance
  constructor
  · exact fun m k => (m.equiv k).symm.injective.subsingleton
  · intro hz
    refine ⟨hp, fun k => ?_⟩
    exact ⟨fun _ => by intros; apply Subsingleton.elim, fun _ => ⟨0, (hz k).elim ..⟩⟩

lemma kunneth_iff_acyclic_right (hp : p.Bilinear R) (van : Y.Acyclic) :
    p.Kunneth R ↔ Z.Acyclic := by
  rw [← flip_kunneth_iff, kunneth_iff_acyclic_left hp.flip van]

variable {X' : Cx.{u'}} {Y' : Cx.{v'}} {Z' : Cx.{w'}}
  [X'.Scalar R] [Y'.Scalar R] [Z'.Scalar R]
  {q : Pairing X' Y' Z'}

section
variable (hp : p.Bilinear R) (hq : q.Bilinear R)
  (a : ∀ i, X.H i →ₗ[R] X'.H i)
  (b : ∀ j, Y.H j →ₗ[R] Y'.H j)
  (c : ∀ k, Z.H k →+ Z'.H k)
  (sq : ∀ {i j k} (h : i+j=k) x y, c k (p.H h x y) = q.H h (a i x) (b j y))

include sq

lemma kunnethMap_naturality (z : Htensor R X Y k) :
    c k (p.kunnethMap hp k z) = q.kunnethMap hq k (GrTensor.map a b k z) := by
  induction z using GrTensor.induction_on <;> simp_all

lemma kunnethMap_bijective_iff
    (ha : ∀ i, Bijective (a i)) (hb : ∀ j, Bijective (b j)) (k : ℤ) :
    Bijective (c k ∘ p.kunnethMap hp k) ↔ Bijective (q.kunnethMap hq k) := by
  have : c k ∘ p.kunnethMap hp k = q.kunnethMap hq k ∘ GrTensor.map a b k :=
    funext (kunnethMap_naturality hp hq a b c sq)
  rw [this, Bijective.of_comp_iff _ (GrTensor.map_bijective ha hb k)]

include hp hq in
lemma kunneth_iff_of_bijective
    (ha : ∀ i, Bijective (a i)) (hb : ∀ j, Bijective (b j)) (hc : ∀ k, Bijective (c k)) :
    p.Kunneth R ↔ q.Kunneth R := by
  have test (k) := kunnethMap_bijective_iff hp hq a b c sq ha hb k
  simp only [Bijective.of_comp_iff' (hc _)] at test
  exact ⟨fun mp => ⟨hq, fun k => (test k).mp (mp.bijective k)⟩,
    fun mq => ⟨hp, fun k => (test k).mpr (mq.bijective k)⟩⟩

include hq in
lemma Kunneth.iff_bijective (mp : p.Kunneth R)
    (ha : ∀ i, Bijective (a i)) (hb : ∀ j, Bijective (b j)) :
    q.Kunneth R ↔ ∀ k, Bijective (c k) := by
  have test (k) := kunnethMap_bijective_iff mp.bilinear hq a b c sq ha hb k
  simp only [Bijective.of_comp_iff _ (mp.bijective _)] at test
  exact ⟨fun mq k => (test k).mpr (mq.bijective k),
    fun hc => ⟨hq, fun k => (test k).mp (hc k)⟩⟩

end

section
variable {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} {c : Z ⟶ₖ Z'}

lemma Maps.kunnethMap (m : p.Maps q a b c)
    (hp : p.Bilinear R) (hq : q.Bilinear R)
    (la : a.Linear R) (lb : b.Linear R) (z : Htensor R X Y k) :
    c.H k (p.kunnethMap hp k z) =
      q.kunnethMap hq k (GrTensor.map (a.HLinear la) (b.HLinear lb) k z) :=
  kunnethMap_naturality hp hq _ _ _ (fun h => m.H h) z

lemma Maps.kunneth_iff (m : p.Maps q a b c)
    (hp : p.Bilinear R) (hq : q.Bilinear R)
    (la : a.Linear R) (lb : b.Linear R) (qa : a.Qiso) (qb : b.Qiso) (qc : c.Qiso) :
    p.Kunneth R ↔ q.Kunneth R :=
  kunneth_iff_of_bijective hp hq (a.HLinear la) (b.HLinear lb) c.H
    (fun h => m.H h) qa qb qc

lemma Maps.kunneth_iff_qiso (m : p.Maps q a b c)
    (hp : p.Kunneth R) (hq : q.Bilinear R)
    (la : a.Linear R) (lb : b.Linear R) (qa : a.Qiso) (qb : b.Qiso) :
    q.Kunneth R ↔ c.Qiso :=
  hp.iff_bijective hq (a.HLinear la) (b.HLinear lb) c.H (fun h => m.H h) qa qb

end

lemma pre_kunneth_iff (hp : p.Bilinear R) {a : X' ⟶ₖ X} {b : Y' ⟶ₖ Y}
    (la : a.Linear R) (lb : b.Linear R) (qa : a.Qiso) (qb : b.Qiso) :
    (p.pre a b).Kunneth R ↔ p.Kunneth R :=
  Maps.kunneth_iff (by intro i j k h x y; rfl) (hp.pre la lb) hp la lb qa qb Hom.qiso_id

lemma post_kunneth_iff (hp : p.Bilinear R) {c : Z ⟶ₖ Z'} (lc : c.Linear R) (qc : c.Qiso) :
    (p.post c).Kunneth R ↔ p.Kunneth R :=
  (Maps.kunneth_iff (by intro i j k h x y; rfl) hp (hp.post lc)
    Hom.linear_id Hom.linear_id Hom.qiso_id Hom.qiso_id qc).symm

lemma Kunneth.post_iff_qiso (hp : p.Kunneth R) {c : Z ⟶ₖ Z'} (lc : c.Linear R) :
    (p.post c).Kunneth R ↔ c.Qiso :=
  Maps.kunneth_iff_qiso (by intro i j k h x y; rfl) hp (hp.bilinear.post lc)
    Hom.linear_id Hom.linear_id Hom.qiso_id Hom.qiso_id

end Pairing
end OAI.NumberTheory.Transcendence.Cx
