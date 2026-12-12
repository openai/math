import OAI.RepresentationTheory.Graded.EquivariantComplexes
import OAI.RepresentationTheory.Graded.QuasiIsomorphisms

/-!
Equivariant matrix modules and the image of their entry maps in cohomology.
-/

/-! Matrices between chosen indices (finite-group-module labels). The linear action on matrices
is coefficientwise, conjugated by row and column actions. Invariants are the matrix
sections. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {G : Type} [Group G] {O : CoordinateRing G}

structure MatrixModule (O : CoordinateRing G) where
  indices : Type
  [fintype : Fintype indices]
  matrixRep : MatrixRep O indices

namespace MatrixModule
open Entry
attribute [instance] fintype

variable (X Y Z : MatrixModule O)
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]

abbrev m := X.matrixRep.m

abbrev mats (V : Type) := Matrix Y.indices X.indices V

@[simp] theorem one [DecidableEq X.indices] : X.m 1 = 1 := X.matrixRep.one

theorem mul (g h : G) : X.m (g*h) = X.m g * X.m h := X.matrixRep.mul g h

theorem mul_inv [DecidableEq X.indices] (g : G) : X.m g * X.m g⁻¹ = 1 := by
  rw [← X.mul]; simp

theorem inv_mul [DecidableEq X.indices] (g : G) : X.m g⁻¹ * X.m g = 1 := by
  rw [← X.mul]; simp

def conjugateAction (ρ : RationalRep O V) (g : G) : X.mats Y V →ₗ[ℂ] X.mats Y V :=
  right (X.m g⁻¹) ∘ₗ left (Y.m g) ∘ₗ map (ρ g)

theorem conjugateAction_def (ρ : RationalRep O V) (g : G) (A : X.mats Y V) :
    X.conjugateAction Y ρ g A = right (X.m g⁻¹) (left (Y.m g) (map (ρ g) A)) :=
  rfl

theorem conjugateAction_apply (ρ : RationalRep O V) (g : G) (A : X.mats Y V) (i j) :
    X.conjugateAction Y ρ g A i j =
    ∑ l, X.m g⁻¹ l j • ∑ k, Y.m g i k • ρ g (A k l) :=
  rfl

theorem conjugateAction_eq (ρ : RationalRep O V) (g : G) (A B : X.mats Y V) :
    X.conjugateAction Y ρ g A = B ↔ right (X.m g) B = left (Y.m g) (map (ρ g) A) := by
  rw [conjugateAction_def]
  constructor
  · rintro rfl
    rw [← right_mul, inv_mul, right_one]
  · intro e
    rw [← e, ← right_mul, mul_inv, right_one]

@[simp] theorem conjugateAction_one (ρ : RationalRep O V) (A : X.mats Y V) :
    X.conjugateAction Y ρ 1 A = A := by
  rw [conjugateAction_def, inv_one, X.one, Y.one, right_one, left_one]
  ext; simp

theorem conjugateAction_mul (ρ : RationalRep O V) (g h : G) (A : X.mats Y V) :
    X.conjugateAction Y ρ (g*h) A = X.conjugateAction Y ρ g (X.conjugateAction Y ρ h A) := by
  simp only [conjugateAction_def, map_right, map_left, left_right, ← left_mul, ← right_mul,
    ← X.mul, ← Y.mul, mul_inv_rev]
  rw [show map (ρ (g*h)) A = map (ρ g) (map (ρ h) A) from Matrix.ext fun _ _ => ρ.mul ..]

def act (r : RegularGroup O) (ρ : RationalRep O V) : RationalRep O (X.mats Y V) where
  act := X.conjugateAction Y ρ
  one := X.conjugateAction_one Y ρ
  mul := X.conjugateAction_mul Y ρ
  poly A := (X.matrixRep.poly.comp r.reg_inv).bilinear
    (Y.matrixRep.poly.bilinear ((Entry.act _ _ ρ).poly A) left) right

theorem act_def (r : RegularGroup O) (ρ : RationalRep O V) (g : G) :
    X.act Y r ρ g = X.conjugateAction Y ρ g := rfl

def hom (ρ : RationalRep O V) : Submodule ℂ (X.mats Y V) where
  carrier := {A | ∀ g, X.conjugateAction Y ρ g A = A}
  zero_mem' _ := map_zero _
  add_mem' h h' g := by rw [map_add,h g,h' g]
  smul_mem' _ _ h g := by rw [map_smul,h g]

variable {α : RationalRep O U} {ρ : RationalRep O V} {σ : RationalRep O W}

theorem mem_hom {A : X.mats Y V} :
    A ∈ X.hom Y ρ ↔ ∀ g, right (X.m g) A = left (Y.m g) (map (ρ g) A) :=
  forall_congr' (fun _ => conjugateAction_eq ..)

variable {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

theorem chainCompatible_conjugateAction (h : EquivariantComplex D ρ) (g : G) :
    ChainCompatible (Entry.cx _ _ D) (Entry.cx _ _ D) (X.conjugateAction Y ρ g) :=
  (chainCompatible_right _ _).comp ((chainCompatible_left _ _).comp
      (Entry.chainCompatible_map (h g)))

theorem equivariantComplex (r : RegularGroup O) (h : EquivariantComplex D ρ) :
    EquivariantComplex (Entry.cx _ _ D) (X.act Y r ρ) :=
  X.chainCompatible_conjugateAction Y h

theorem stable (h : EquivariantComplex D ρ) :
    Subcomplex (Entry.cx _ _ D) (X.hom Y ρ) :=
  ⟨fun z _ hA g => by rw [(X.chainCompatible_conjugateAction Y h g).grade.scale, hA g],
   fun _ hA g => by rw [(X.chainCompatible_conjugateAction Y h g).d, hA g]⟩

def cx (h : EquivariantComplex D ρ) : Complex ℂ (X.hom Y ρ) := (X.stable Y h).sub

theorem into (h : EquivariantComplex D ρ) :
    ChainCompatible (X.cx Y h) (Entry.cx _ _ D) (X.hom Y ρ).subtype :=
  (X.stable Y h).into

theorem mem {h : EquivariantComplex D ρ} {d : Degree} {A : X.hom Y ρ} :
    A ∈ (X.cx Y h).component d ↔ ∀ i j, A.val i j ∈ D.component d :=
  (X.stable Y h).grade.mem_sub.trans Entry.mem

@[simp] theorem d_apply (h : EquivariantComplex D ρ) (A : X.hom Y ρ) (i j) :
    ((X.cx Y h).d A).val i j = D.d (A.val i j) := rfl

theorem conjugateAction_map {f : V →ₗ[ℂ] W} (h : ρ.Intertwines σ f) (g : G) (A : X.mats Y V) :
    X.conjugateAction Y σ g (map f A) = map f (X.conjugateAction Y ρ g A) := by
  simp only [conjugateAction_def, map_right, map_left]
  rw [show map f (map (ρ g) A) = map (σ g) (map f A) from Matrix.ext fun _ _ => h g _]

theorem map_mem {f : V →ₗ[ℂ] W} (h : ρ.Intertwines σ f) :
    ∀ A ∈ X.hom Y ρ, map f A ∈ X.hom Y σ :=
  fun A hA g => by rw [conjugateAction_map _ _ h,hA g]

def coeff {f : V →ₗ[ℂ] W} (h : ρ.Intertwines σ f) : X.hom Y ρ →ₗ[ℂ] X.hom Y σ :=
  (map f).restrict (X.map_mem Y h)

theorem chainCompatible_coeff (hρ : EquivariantComplex D ρ) (hσ : EquivariantComplex E σ)
    {f : V →ₗ[ℂ] W} (h : ρ.Intertwines σ f) (hf : ChainCompatible D E f) :
    ChainCompatible (X.cx Y hρ) (X.cx Y hσ) (X.coeff Y h) :=
  (Entry.chainCompatible_map hf).restrict (X.stable Y hρ) (X.stable Y hσ) _

def EquiPair (α : RationalRep O U) (ρ : RationalRep O V) (σ : RationalRep O W)
    (b : U →ₗ[ℂ] V →ₗ[ℂ] W) : Prop :=
  ∀ g u v, σ g (b u v) = b (α g u) (ρ g v)

section Pair
variable {b : U →ₗ[ℂ] V →ₗ[ℂ] W}

theorem conjugateAction_pair (h : EquiPair α ρ σ b) (g : G) (A : Y.mats Z U) (B : X.mats Y V) :
    X.conjugateAction Z σ g (pair b A B) = pair b (Y.conjugateAction Z α g A)
      (X.conjugateAction Y ρ g B) := by
  rw [conjugateAction_eq, right_pair, (X.conjugateAction_eq Y ρ g B _).mp rfl,
    ← pair_slide, (Y.conjugateAction_eq Z α g A _).mp rfl, ← left_pair]
  congr 1
  ext
  simp [pair_apply, h _]

theorem pair_mem (h : EquiPair α ρ σ b) :
    ∀ A ∈ Y.hom Z α, ∀ B ∈ X.hom Y ρ, pair b A B ∈ X.hom Z σ :=
  fun A hA B hB g => by rw [conjugateAction_pair _ Y _ h,hA g,hB g]

def comp (h : EquiPair α ρ σ b) :
    Y.hom Z α →ₗ[ℂ] X.hom Y ρ →ₗ[ℂ] X.hom Z σ :=
  restrictPair (pair b) (X.pair_mem Y Z h)

theorem comp_ok (hα : EquivariantComplex C α) (hρ : EquivariantComplex D ρ)
    (hσ : EquivariantComplex E σ)
    (h : EquiPair α ρ σ b) (hb : IsChainPairing C D E b) :
    IsChainPairing (Y.cx Z hα) (X.cx Y hρ) (X.cx Z hσ) (X.comp Y Z h) :=
  (Entry.pair_ok hb).restrict (Y.stable Z hα) (X.stable Y hρ) (X.stable Z hσ) _

end Pair

abbrev scalar := X.hom Y (RationalRep.trivial O ℂ)

theorem mem_scalar {A : X.mats Y ℂ} :
    A ∈ X.scalar Y ↔ ∀ g, A * X.m g = Y.m g * A := by
  rw [scalar, mem_hom]
  simp_rw [right_eq, left_eq]
  rfl

variable {A : Type} [Ring A] [_root_.Algebra ℂ A] {F : DGAlgebra ℂ A} {η : RationalRep O A}

theorem equiPair_mul (h : MultiplicativeAction η) :
    EquiPair η η η (LinearMap.mul ℂ A) :=
  h.mul

theorem one_mem [DecidableEq X.indices] (h : MultiplicativeAction η) :
    (1 : Matrix _ _ A) ∈ X.hom X η := by
  rw [mem_hom]
  intro g
  rw [show map (η g) 1 = (1 : Matrix X.indices X.indices A) from ?_,
    left_matrix, right_matrix, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [map_apply, Matrix.one_apply]; split
  · exact h.one g
  · exact map_zero _

def ident (h : MultiplicativeAction η) : X.hom X η := ⟨1, X.one_mem h⟩

@[simp] theorem ident_val [DecidableEq X.indices] (h : MultiplicativeAction η) :
    (X.ident h).val = 1 := by
  ext; simp [ident, Matrix.one_apply]

theorem unit_h (h : EquivariantDGA F η) :
    X.ident h.acts ∈ (X.cx X h.equivariantComplex).component 0 := by
  rw [X.mem X, ident_val]
  intro i j
  rw [Matrix.one_apply]; split
  · exact F.one_mem
  · exact Submodule.zero_mem _

def product (h : MultiplicativeAction η) :
    Y.hom Z η →ₗ[ℂ] X.hom Y η →ₗ[ℂ] X.hom Z η :=
  X.comp Y Z (equiPair_mul h)

@[simp] theorem product_val (h : MultiplicativeAction η) (M : Y.hom Z η) (N : X.hom Y η) :
    (X.product Y Z h M N).val = M.val * N.val :=
  rfl

theorem product_ok (h : EquivariantDGA F η) :
    IsChainPairing (Y.cx Z h.equivariantComplex) (X.cx Y h.equivariantComplex)
      (X.cx Z h.equivariantComplex) (X.product Y Z h.acts) :=
  X.comp_ok Y Z _ _ _ _ (pair_mul _)

end MatrixModule

end

end OAI.RepresentationTheory.Graded

/-! Outer tensor matrices. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {G G' : Type} [Group G] [Group G'] {O : CoordinateRing G} {O' : CoordinateRing G'}
    {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {α : RationalRep O U} {β : RationalRep O' V} {C : Complex ℂ U} {D : Complex ℂ V}

theorem EquivariantComplex.outer (h : EquivariantComplex C α) (k : EquivariantComplex D β) :
    EquivariantComplex (tensorCx C D) (α.outer β) :=
  fun z => (h z.1).tensor (k z.2)

namespace MatrixModule
variable (X Y : MatrixModule O) (X' Y' : MatrixModule O')

def externalTensor : MatrixModule (O.prod O') where
  indices := X.indices × X'.indices
  matrixRep :=
    { m := fun z => reindexedKron (.refl _) (.refl _) (X.m z.1) (X'.m z.2)
      one' := by simp [reindexedKron_one]; congr; exact Subsingleton.elim ..
      mul := by intros; rw [reindexedKron_mul,← X.mul,← X'.mul]; rfl
      regular := fun i j => mul_mem
        (IsRegular.fst (X.matrixRep.regular i.1 j.1))
        (IsRegular.snd (X'.matrixRep.regular i.2 j.2)) }

theorem externalTensor_m (z : G × G') (i j) :
    (X.externalTensor X').m z i j = X.m z.1 i.1 j.1 * X'.m z.2 i.2 j.2 :=
  rfl

def kroneckerEquiv :
    X.mats Y U ⊗[ℂ] X'.mats Y' V ≃ₗ[ℂ]
      (X.externalTensor X').mats (Y.externalTensor Y') (U ⊗[ℂ] V) :=
  kroneckerTMulLinearEquiv ..

@[simp] theorem kroneckerEquiv_tmul (M : X.mats Y U) (N : X'.mats Y' V) (i j) :
    X.kroneckerEquiv Y X' Y' (M ⊗ₜ[ℂ] N) i j = M i.1 j.1 ⊗ₜ[ℂ] N i.2 j.2 :=
  rfl

theorem kroneckerEquiv_entry (x : X.mats Y U ⊗[ℂ] X'.mats Y' V) (i j) :
    X.kroneckerEquiv Y X' Y' x i j = TensorProduct.map
      (Matrix.entryLinearMap ℂ U i.1 j.1) (Matrix.entryLinearMap ℂ V i.2 j.2) x := by
  induction x with
  | tmul => rfl
  | add => simp [*]

theorem chainCompatible_kroneckerEquiv (C : Complex ℂ U) (D : Complex ℂ V) :
    ChainCompatible (tensorCx (Entry.cx _ _ C) (Entry.cx _ _ D)) (Entry.cx _ _ (tensorCx C D))
      (X.kroneckerEquiv Y X' Y').toLinearMap := by
  rw [Entry.chainCompatible_iff]
  intro i j
  have e : (Matrix.entryLinearMap ℂ (U ⊗[ℂ] V) i j) ∘ₗ
        (X.kroneckerEquiv Y X' Y').toLinearMap = TensorProduct.map
          (Matrix.entryLinearMap ℂ U i.1 j.1) (Matrix.entryLinearMap ℂ V i.2 j.2) :=
    LinearMap.ext fun t => X.kroneckerEquiv_entry Y X' Y' t i j
  rw [e]
  exact (Entry.entry ..).tensor (Entry.entry ..)

theorem sum_externalTensor {W : Type} [AddCommMonoid W] (f : (X.externalTensor X').indices → W) :
    ∑ i, f i = ∑ i₁, ∑ i₂, f (i₁, i₂) :=
  Fintype.sum_prod_type _

theorem conjugateAction_kroneckerEquiv (α : RationalRep O U) (β : RationalRep O' V) (z : G × G')
    (x : X.mats Y U ⊗[ℂ] X'.mats Y' V) :
    (X.externalTensor X').conjugateAction (Y.externalTensor Y') (α.outer β) z
      (X.kroneckerEquiv Y X' Y' x) =
      X.kroneckerEquiv Y X' Y' (TensorProduct.map (X.conjugateAction Y α z.1)
          (X'.conjugateAction Y' β z.2) x) := by
  induction x with
  | add => simp [*]
  | tmul =>
    ext
    rw [TensorProduct.map_tmul, kroneckerEquiv_tmul]
    simp only [conjugateAction_apply, sum_externalTensor, externalTensor_m, Prod.fst_inv,
        Prod.snd_inv, kroneckerEquiv_tmul,
      RationalRep.outer_tmul, Finset.smul_sum, TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    simp only [mul_assoc, mul_comm, mul_left_comm]

theorem kroneckerEquiv_inv (x : X.mats Y U ⊗[ℂ] X'.mats Y' V) :
    X.kroneckerEquiv Y X' Y' x ∈ (X.externalTensor X').hom (Y.externalTensor Y') (α.outer β) ↔
      x ∈ (TensorProduct.map (X.hom Y α).subtype (X'.hom Y' β).subtype).range := by
  rw [tensor_inv (S := X.hom Y α) (T := X'.hom Y' β) (X.conjugateAction Y α)
      (X'.conjugateAction Y' β)
    (X.conjugateAction_one _ _) (X'.conjugateAction_one _ _) (fun _ => Iff.rfl) (fun _ => Iff.rfl)]
  change (∀ _, _ = _) ↔ _
  simp only [conjugateAction_kroneckerEquiv, EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h g g' => h (g, g'), fun h z => h z.1 z.2⟩

def tensorHomEquiv (α : RationalRep O U) (β : RationalRep O' V) :
    X.hom Y α ⊗[ℂ] X'.hom Y' β ≃ₗ[ℂ]
      (X.externalTensor X').hom (Y.externalTensor Y') (α.outer β) :=
  LinearEquiv.ofBijective (((X.kroneckerEquiv Y X' Y').toLinearMap ∘ₗ
    TensorProduct.map (X.hom Y α).subtype (X'.hom Y' β).subtype).codRestrict _
      fun x => (kroneckerEquiv_inv ..).mpr ⟨x,rfl⟩) (by
        constructor
        · intro a b e
          exact tensor_inj (X.hom Y α).subtype_injective (X'.hom Y' β).subtype_injective
            ((X.kroneckerEquiv Y X' Y').injective (congrArg Subtype.val e))
        · rintro ⟨z, h⟩
          obtain ⟨x, rfl⟩ := (X.kroneckerEquiv Y X' Y').surjective z
          obtain ⟨y, rfl⟩ := (kroneckerEquiv_inv ..).mp h
          exact ⟨y, rfl⟩)

theorem chainCompatible_tensorHomEquiv (h : EquivariantComplex C α) (k : EquivariantComplex D β) :
    ChainCompatible (tensorCx (X.cx Y h) (X'.cx Y' k))
      ((X.externalTensor X').cx (Y.externalTensor Y') (h.outer k))
      (X.tensorHomEquiv Y X' Y' α β).toLinearMap :=
  (into _ _ (h.outer k)).cancel_left Subtype.val_injective
    ((chainCompatible_kroneckerEquiv ..).comp ((into ..).tensor (into ..)))

end MatrixModule

end

end OAI.RepresentationTheory.Graded

/-! Reading the scalar part of matrix sections. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {G : Type} [Group G] {O : CoordinateRing G}
    {A : Type} [Ring A] [_root_.Algebra ℂ A]
    {F : DGAlgebra ℂ A} {ρ : RationalRep O A}

structure GradedAugmentation (h : EquivariantDGA F ρ) (ε : A →ₐ[ℂ] ℂ) : Prop where
  dmap : IsDGMap F scalarDG ε
  maps : ρ.Intertwines (RationalRep.trivial O ℂ) ε.toLinearMap
  degree_zero_scalar : ∀ x ∈ F.component 0, algebraMap ℂ A (ε x) = x

namespace MatrixModule
variable (X Y : MatrixModule O) (h : EquivariantDGA F ρ)

theorem includeScalar_maps (h : EquivariantDGA F ρ) :
    (RationalRep.trivial O ℂ).Intertwines ρ (Algebra.ofId ℂ A).toLinearMap :=
  fun g c => ((h.acts.hom g).commutes c).symm

def includeScalar : X.scalar Y →ₗ[ℂ] X.hom Y ρ :=
  X.coeff Y (includeScalar_maps h)

theorem includeScalar_val (M : X.scalar Y) (i j) :
    (X.includeScalar Y h M).val i j = algebraMap ℂ A (M.val i j) :=
  rfl

theorem includeScalar_gr (M : X.scalar Y) :
    X.includeScalar Y h M ∈ (X.cx Y h.equivariantComplex).component 0 :=
  (mem ..).mpr (fun _ _ => (underlyingGrading F).scalar _)

theorem includeScalar_d (M : X.scalar Y) :
    (X.cx Y h.equivariantComplex).d (X.includeScalar Y h M) = 0 :=
  Subtype.ext (Matrix.ext fun _ _ => (derives_d F).scalar _)

def scalarClass : X.scalar Y →ₗ[ℂ] Cohomology (X.cx Y h.equivariantComplex) :=
  extendClass _ ∘ₗ X.includeScalar Y h

theorem scalarClass_eq (M : X.scalar Y) :
    X.scalarClass Y h M = classOf (X.cx Y h.equivariantComplex) (X.includeScalar Y h M)
      (X.includeScalar_d Y h M) :=
  by rw [scalarClass,LinearMap.comp_apply]; exact extendClass_eq _

theorem scalarClass_gr (M : X.scalar Y) :
    X.scalarClass Y h M ∈ (cohomologyGrading (X.cx Y h.equivariantComplex)).component 0 := by
  rw [scalarClass_eq]; exact classOf_degree _ (includeScalar_gr ..)

variable {h} {ε : A →ₐ[ℂ] ℂ} (p : GradedAugmentation h ε)

def applyAugmentation : Cohomology (X.cx Y h.equivariantComplex) →ₗ[ℂ] X.scalar Y :=
  descendCohomology (X.coeff Y p.maps) (fun _ =>
    Subtype.ext (Matrix.ext fun _ _ => p.dmap.chainCompatible.d _))

theorem applyAugmentation_classOf (M : X.hom Y ρ) (hm : (X.cx Y h.equivariantComplex).d M = 0) :
    X.applyAugmentation Y p (classOf _ M hm) = X.coeff Y p.maps M :=
  descendCohomology_classOf ..

@[simp] theorem applyAugmentation_scalarClass (M : X.scalar Y) :
    X.applyAugmentation Y p (X.scalarClass Y h M) = M := by
  rw [scalarClass_eq, applyAugmentation_classOf]
  exact Subtype.ext (Matrix.ext fun _ _ => ε.commutes _)

theorem includeScalar_clear {M : X.hom Y ρ} (hm : M ∈ (X.cx Y h.equivariantComplex).component 0) :
    X.includeScalar Y h (X.coeff Y p.maps M) = M :=
  Subtype.ext (Matrix.ext fun i j => p.degree_zero_scalar _ ((mem ..).mp hm i j))

theorem scalarClass_applyAugmentation {x : Cohomology (X.cx Y h.equivariantComplex)}
    (hx : x ∈ (cohomologyGrading (X.cx Y h.equivariantComplex)).component 0) :
    X.scalarClass Y h (X.applyAugmentation Y p x) = x := by
  obtain ⟨M, hm, _, rfl⟩ := rep_degree hx
  rw [applyAugmentation_classOf, scalarClass_eq]
  exact classOf_congr (includeScalar_clear X Y p hm)

theorem applyAugmentation_zero {d : Degree} (hd : d ≠ 0)
    {x : Cohomology (X.cx Y h.equivariantComplex)}
    (hx : x ∈ (cohomologyGrading (X.cx Y h.equivariantComplex)).component d) :
    X.applyAugmentation Y p x = 0 := by
  obtain ⟨M, hm, _, rfl⟩ := rep_degree hx
  rw [applyAugmentation_classOf]
  ext i j
  exact scalarDG_vanishes hd (p.dmap.chainCompatible.grade ((mem ..).mp hm i j))

end MatrixModule

end

end OAI.RepresentationTheory.Graded

/-! Cohomology/invariants for matrix sections. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

namespace Entry
variable {I J : Type} [Fintype I] [Fintype J]

def entriesOnCohomology (D : Complex ℂ V) :
    Cohomology (cx I J D) →ₗ[ℂ] Matrix I J (Cohomology D) where
  toFun x := Matrix.of fun i j => (entry D i j).co x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem read_classOf (M : Matrix I J V) (h : (cx I J D).d M = 0) (i j) :
    entriesOnCohomology D (classOf _ M h) i j = classOf D (M i j) (congrArg (fun X => X i j) h) :=
  rfl

theorem read_eq (M : Matrix I J V) (h : (cx I J D).d M = 0) :
    entriesOnCohomology D (classOf _ M h) = map (extendClass D) M :=
  Matrix.ext fun i j => (extendClass_eq (x := M i j) (D := D) (congrArg (fun X => X i j) h)).symm

variable (I J) in
theorem entriesOnCohomology_bijective (D : Complex ℂ V) :
    Function.Bijective (entriesOnCohomology (I := I) (J := J) D) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨M, h, rfl⟩ := rep x
    have e (i j) : ∃ z, D.d z = M i j := (classOf_eq_zero _).mp (congrArg (fun N => N i j) hx)
    choose z hz using e
    exact (classOf_eq_zero h).mpr ⟨Matrix.of z, Matrix.ext hz⟩
  · intro M
    choose x hx hx' using fun i j => rep (M i j)
    exact ⟨classOf _ (Matrix.of x) (Matrix.ext hx), Matrix.ext hx'⟩

end Entry

variable {G : Type} [Group G] {O : CoordinateRing G} {ρ : RationalRep O V}

namespace EquivariantComplex
variable (h : EquivariantComplex D ρ)

def cycles (h : EquivariantComplex D ρ) : RationalRep O D.d.ker := ρ.sub _ h.d.ker

def co : RationalRep O (Cohomology D) := h.cycles.desc (cycleQuotient D) (cycleQuotient_surj D)
  (fun g => (h g).co) (fun _ _ => rfl)

theorem co_classOf (g : G) (x : V) (hx : D.d x = 0) :
    h.co g (classOf D x hx) =
      classOf D (ρ g x) (by rw [← (h g).d, hx, map_zero]) :=
  rfl

theorem maps_cycleQuotient : h.cycles.Intertwines h.co (cycleQuotient D) := fun _ _ => rfl

theorem fixed_mem (x : Cohomology h.fixed) : h.into.co x ∈ h.co.invariants := by
  obtain ⟨x, hx, rfl⟩ := rep x
  intro g
  rw [ChainCompatible.co_classOf, co_classOf]
  exact classOf_congr (x.property g)

theorem fixed_inj (r : Reductive O) : Function.Injective h.into.co := by
  rw [injective_iff_map_eq_zero]
  intro x e
  obtain ⟨x, hx, rfl⟩ := rep x
  rw [ChainCompatible.co_classOf, classOf_eq_zero] at e
  obtain ⟨y, hy, hy'⟩ := r.invariants_lift h.d x.property e
  exact (classOf_eq_zero hx).mpr ⟨⟨y, hy⟩, Subtype.ext hy'⟩

theorem fixed_range (r : Reductive O) : h.into.co.range = h.co.invariants := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact h.fixed_mem x
  · intro hx
    obtain ⟨v, hv, rfl⟩ := r.invariants_lift h.maps_cycleQuotient hx (cycleQuotient_surj D x)
    exact ⟨classOf h.fixed ⟨v.val, fun g => congrArg Subtype.val (hv g)⟩
      (Subtype.ext v.property), rfl⟩

end EquivariantComplex

namespace MatrixModule
open Entry
variable (X Y : MatrixModule O) (h : EquivariantComplex D ρ)

theorem read_conjugateAction (g : G) (x : Cohomology (Entry.cx Y.indices X.indices D)) :
    Entry.entriesOnCohomology D ((X.chainCompatible_conjugateAction Y h g).co x) =
      X.conjugateAction Y h.co g (Entry.entriesOnCohomology D x) := by
  obtain ⟨M, hm, rfl⟩ := rep x
  rw [ChainCompatible.co_classOf, read_eq, conjugateAction_def, map_right, map_left,
      conjugateAction_def]
  congr 2
  ext
  erw [map_apply, map_apply, map_apply, read_classOf, h.co_classOf]
  exact extendClass_eq _

def entriesOnCohomology : Cohomology (X.cx Y h) →ₗ[ℂ] X.mats Y (Cohomology D) :=
  Entry.entriesOnCohomology D ∘ₗ (X.into Y h).co

theorem entriesOnCohomology_classOf (M : X.hom Y ρ) (hm : (X.cx Y h).d M = 0) (i j) :
    X.entriesOnCohomology Y h (classOf _ M hm) i j =
      classOf D (M.val i j) (congrArg (fun N => N.val i j) hm) :=
  rfl

theorem entriesOnCohomology_mem (x : Cohomology (X.cx Y h)) :
    X.entriesOnCohomology Y h x ∈ X.hom Y h.co := by
  intro g
  rw [MatrixModule.entriesOnCohomology, LinearMap.comp_apply, ← read_conjugateAction]
  obtain ⟨M, hm, rfl⟩ := rep x
  rw [ChainCompatible.co_classOf, ChainCompatible.co_classOf]
  exact congrArg (Entry.entriesOnCohomology D) (classOf_congr (M.property g))

theorem entriesOnCohomology_inj (r : Reductive O) :
    Function.Injective (X.entriesOnCohomology Y h) := by
  have hi : Function.Injective (X.into Y h).co :=
    (X.equivariantComplex Y r.toRegularGroup h).fixed_inj r
  intro x y e
  exact hi ((entriesOnCohomology_bijective Y.indices X.indices D).injective e)

theorem entriesOnCohomology_range (r : Reductive O) :
    (X.entriesOnCohomology Y h).range = X.hom Y h.co := by
  ext M
  constructor
  · rintro ⟨x, rfl⟩; exact X.entriesOnCohomology_mem Y h x
  · intro hm
    obtain ⟨x, rfl⟩ := (entriesOnCohomology_bijective ..).surjective M
    have hx : x ∈ (X.into Y h).co.range := by
      have e : (X.into Y h).co.range = (X.equivariantComplex Y r.toRegularGroup h).co.invariants :=
        (X.equivariantComplex Y r.toRegularGroup h).fixed_range r
      rw [e]
      intro g
      apply (entriesOnCohomology_bijective ..).injective
      change Entry.entriesOnCohomology D ((X.chainCompatible_conjugateAction Y h g).co x) =
        Entry.entriesOnCohomology D x
      rw [read_conjugateAction]
      exact hm g
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, rfl⟩

end MatrixModule

end

end OAI.RepresentationTheory.Graded
