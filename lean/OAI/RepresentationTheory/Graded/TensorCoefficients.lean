import OAI.CategoryTheory.DG.SplitDiagram
import OAI.RepresentationTheory.Graded.MatrixLabels
import OAI.RepresentationTheory.Graded.MatrixTensor

/-!
Tensor products of coefficient systems and their splitting over disjoint sets of slots.
-/

/-! Signed tensor associativity and commutativity. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {A B C : Type}
    [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B] [Ring C] [_root_.Algebra ℂ C]
    {R : AlgebraGrading A} {S : AlgebraGrading B} {T : AlgebraGrading C}

theorem AlgebraGrading.GradedCommute.post {D : Type} [Ring D] [_root_.Algebra ℂ D]
    {f : A →ₐ[ℂ] C} {g : B →ₐ[ℂ] C} (h : R.GradedCommute S f g) (k : C →ₐ[ℂ] D) :
    R.GradedCommute S (k.comp f) (k.comp g) := by
  intro i j a b ha hb
  simp only [AlgHom.comp_apply, ← map_mul, ← map_smul]
  rw [h ha hb]

namespace GradedTensor

@[simp] theorem bimap_left {A' B' : Type} [Ring A'] [_root_.Algebra ℂ A'] [Ring B']
    [_root_.Algebra ℂ B']
    {R' : AlgebraGrading A'} {S' : AlgebraGrading B'}
    (f : A →ₐ[ℂ] A') (g : B →ₐ[ℂ] B')
    (hf : PreservesParity R R' f) (hg : PreservesParity S S' g) (a : A) :
    bimap f g hf hg (left R S a) = left R' S' (f a) := by
  simp [bimap]

@[simp] theorem bimap_right {A' B' : Type} [Ring A'] [_root_.Algebra ℂ A'] [Ring B']
    [_root_.Algebra ℂ B']
    {R' : AlgebraGrading A'} {S' : AlgebraGrading B'}
    (f : A →ₐ[ℂ] A') (g : B →ₐ[ℂ] B')
    (hf : PreservesParity R R' f) (hg : PreservesParity S S' g) (b : B) :
    bimap f g hf hg (right R S b) = right R' S' (g b) := by
  simp [bimap]

def exchange (R : AlgebraGrading A) (S : AlgebraGrading B) :
    GradedTensor R S →ₐ[ℂ] GradedTensor S R :=
  desc _ _ (cross S R).symm

@[simp] theorem exchange_left (a : A) :
    exchange R S (left R S a) = right S R a :=
  desc_left ..

@[simp] theorem exchange_right (b : B) :
    exchange R S (right R S b) = left S R b :=
  desc_right ..

theorem exchange_tmul {i : Degree} {a : A} (ha : a ∈ R.component i) (b : B) :
    exchange R S (tmul R S a b) =
      tmul S R (scale S.toGrading (signElement i) b) a := by
  rw [← left_right, map_mul, exchange_left, exchange_right, (cross S R).symm.mul_eq_sign_swap ha,
      left_right]

private def includeFirstTwo (R : AlgebraGrading A) (S : AlgebraGrading B) (T : AlgebraGrading C) :
    GradedTensor R S →ₐ[ℂ] GradedTensor R (gra S T) :=
  desc _ _ ((cross R (gra S T)).pre (left_grade S T).preservesParity)

def rotate (R : AlgebraGrading A) (S : AlgebraGrading B) (T : AlgebraGrading C) :
    GradedTensor (gra R S) T →ₐ[ℂ] GradedTensor R (gra S T) :=
  desc (includeFirstTwo R S T) ((right _ _).comp (right _ _)) (by
    rw [cross_iff, includeFirstTwo, desc_comp_left, desc_comp_right]
    exact ⟨(cross _ _).pre (right_grade S T).preservesParity, (cross S T).post _⟩)

@[simp] theorem rotate_left_left (a : A) :
    rotate R S T (left _ _ (left _ _ a)) = left _ _ a := by simp [rotate,includeFirstTwo]

@[simp] theorem rotate_left_right (b : B) :
    rotate R S T (left _ _ (right _ _ b)) = right _ _ (left _ _ b) := by simp [rotate,includeFirstTwo]

@[simp] theorem rotate_right (c : C) :
    rotate R S T (right _ _ c) = right _ _ (right _ _ c) := by simp [rotate]

theorem rotate_tmul (a : A) (b : B) (c : C) :
    rotate R S T (tmul _ _ (tmul _ _ a b) c) = tmul _ _ a (tmul _ _ b c) := by
  simp only [← left_right, map_mul, rotate_left_left, rotate_left_right, rotate_right, mul_assoc]

variable {D : DGAlgebra ℂ A} {E : DGAlgebra ℂ B} {F : DGAlgebra ℂ C}

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DGCat

theorem braid_apply (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B)
    (u : GradedTensor (underlyingGrading D) (underlyingGrading E)) :
    CochainMap.map (β_ (Cochain.bundle D.toComplex) (Cochain.bundle E.toComplex)).hom u =
      exchange (underlyingGrading D) (underlyingGrading E) u := by
  let l :
      GradedTensor (underlyingGrading D) (underlyingGrading E) →ₗ[ℂ] GradedTensor
        (underlyingGrading E) (underlyingGrading D) :=
    CochainMap.map (β_ (Cochain.bundle D.toComplex) (Cochain.bundle E.toComplex)).hom
  change l u = _
  induction u using induction_right with
  | zero => simp
  | add => simp [*]
  | on j a b hb =>
    induction a using (underlyingGrading D).toGrading.induction with
    | A => simp [*]
    | H i a ha =>
      rw [exchange_tmul ha, scale_signElement hb, map_smul, LinearMap.smul_apply]
      exact Tensor.symmH_eq (Cochain.bundle D.toComplex) (Cochain.bundle E.toComplex) ha hb

theorem assoc_apply (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) (F : DGAlgebra ℂ C)
    (u : GradedTensor (gra (underlyingGrading D) (underlyingGrading E)) (underlyingGrading F)) :
    CochainMap.map (α_ (Cochain.bundle D.toComplex) (Cochain.bundle E.toComplex)
        (Cochain.bundle F.toComplex)).hom u =
      rotate (underlyingGrading D) (underlyingGrading E) (underlyingGrading F) u := by
  let l :
      GradedTensor (gra (underlyingGrading D) (underlyingGrading E)) (underlyingGrading F) →ₗ[ℂ]
        GradedTensor (underlyingGrading D) (gra (underlyingGrading E) (underlyingGrading F)) :=
    CochainMap.map (α_ (Cochain.bundle D.toComplex) (Cochain.bundle E.toComplex) (Cochain.bundle F.toComplex)).hom
  change l u = _
  induction u using induction with
  | zero => simp
  | add => simp [*]
  | tmul x c =>
    induction x using induction with
    | zero => simp
    | add => simp [*]
    | tmul => rw [rotate_tmul]; rfl

end GradedTensor

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG

abbrev underlyingChain (D : DGAlgebra ℂ A) : Cochain := Cochain.bundle D.toComplex

namespace IsDGMap
variable {A' B' : Type}
    [Ring A'] [_root_.Algebra ℂ A'] [Ring B'] [_root_.Algebra ℂ B']
    {D : DGAlgebra ℂ A} {E : DGAlgebra ℂ B} {D' : DGAlgebra ℂ A'} {E' : DGAlgebra ℂ B'}
    {f : A →ₐ[ℂ] A'} {g : B →ₐ[ℂ] B'}

abbrev chain (h : IsDGMap D D' f) : underlyingChain D ⟶ underlyingChain D' := h.chainCompatible.map

abbrev tensorMap (h : IsDGMap D D' f) (k : IsDGMap E E' g) :
    GradedTensor (underlyingGrading D) (underlyingGrading E) →ₐ[ℂ] GradedTensor
      (underlyingGrading D') (underlyingGrading E') :=
  GradedTensor.bimap f g h.graded.preservesParity k.graded.preservesParity

theorem tensor_apply (h : IsDGMap D D' f) (k : IsDGMap E E' g)
    (u : GradedTensor (underlyingGrading D) (underlyingGrading E)) :
    CochainMap.map (h.chain ⊗ₘ k.chain) u = h.tensorMap k u := by
  let l :
      GradedTensor (underlyingGrading D) (underlyingGrading E) →ₗ[ℂ] GradedTensor
        (underlyingGrading D') (underlyingGrading E') :=
    CochainMap.map (h.chain ⊗ₘ k.chain)
  change l u = _
  induction u using GradedTensor.induction with
  | zero => simp
  | add => simp [*]
  | tmul => rw [tensorMap,GradedTensor.bimap_tmul]; rfl

end IsDGMap

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open MonoidalCategory OAI.CategoryTheory.BigradedDG

abbrev CoefficientSystem.grading (D : CoefficientSystem J) (x : J) := underlyingGrading (D.dg x)

section
variable {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    {F : DGAlgebra ℂ A} {T : DGAlgebra ℂ B}

theorem IsDGMap.symm {e : A ≃ₐ[ℂ] B} (h : IsDGMap F T e.toAlgHom) :
    IsDGMap T F e.symm.toAlgHom :=
  .of_chainCompatible (ChainCompatible.symm (f := e.toLinearEquiv) h.chainCompatible)

end

namespace CoefficientSystem

variable (D : CoefficientSystem J)

def emptyEquiv (hx : IsEmpty (Slot x)) : D.A x ≃ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℂ (D.A x)) (D.scalar_of_empty hx)).symm

theorem dtip (hx : IsEmpty (Slot x)) :
    IsDGMap (D.dg x) scalarDG (D.emptyEquiv hx).toAlgHom :=
  IsDGMap.symm (e := (D.emptyEquiv hx).symm) (scalarDG_map (D.dg x))

def zeroIso (hx : IsEmpty (Slot x)) : underlyingChain (D.dg x) ≅ 𝟙_ Cochain where
  hom := (D.dtip hx).chain
  inv := (scalarDG_map (D.dg x)).chain
  hom_inv_id := CochainMap.eq_of_apply_eq (D.emptyEquiv hx).symm_apply_apply
  inv_hom_id := CochainMap.eq_of_apply_eq (D.emptyEquiv hx).apply_symm_apply

theorem zero_natural (E : CoefficientSystem J) {f : D.A x →ₐ[ℂ] E.A y}
    (hf : IsDGMap (D.dg x) (E.dg y) f)
    (hx : IsEmpty (Slot x)) (hy : IsEmpty (Slot y)) :
    hf.chain ≫ (E.zeroIso hy).hom = (D.zeroIso hx).hom := by
  apply CochainMap.eq_of_apply_eq
  intro u
  change E.emptyEquiv hy (f u) = D.emptyEquiv hx u
  obtain ⟨z, rfl⟩ := (D.scalar_of_empty hx).2 u
  rw [f.commutes, (D.emptyEquiv hx).commutes, (E.emptyEquiv hy).commutes]

end CoefficientSystem

open GradedTensor

structure TensorCoefficients (J : Type u) [Category.{v} J]
    [HasProjections J] extends CoefficientSystem J where
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} :
    Cuts p q → A x →ₐ[ℂ] GradedTensor (underlyingGrading (dg a)) (underlyingGrading (dg b))
  dsplit {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    IsDGMap (dg x) (GradedTensor.dg (dg a) (dg b)) (split c)
  natural {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
      {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
      (cx : Cuts p q) (cy : Cuts p' q')
      (hf : Active f) (hl : Active l) (hr : Active r)
      (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r)
      (v : A x) :
    split cy (map hf v) = (dmap hl).tensorMap (dmap hr) (split cx v)
  flip {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (v : A x) :
    split c.flip v = exchange _ _ (split c v)
  cons {x e : J} {p : x ⟶ e} {q : x ⟶ x} (c : Cuts p q) (eq : q = 𝟙 x) (v : A x) :
    split c v = right _ _ v
  coassoc {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
      (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h) (v : A x) :
    rotate (underlyingGrading (dg a)) (underlyingGrading (dg b)) (underlyingGrading (dg c))
      ((dsplit d).tensorMap (.id (dg c)) (split f v)) =
    (IsDGMap.id (dg a)).tensorMap (dsplit e) (split g v)

namespace TensorCoefficients

variable (D : TensorCoefficients J)

def chainDiagram : SplitDiagram J Cochain where
  obj x := underlyingChain (D.dg x)
  map hf := (D.dmap hf).chain
  map_id _ := CochainMap.eq_of_apply_eq D.map_id
  map_comp hf hg := CochainMap.eq_of_apply_eq (D.map_comp hf hg)
  unit hx := D.zeroIso hx
  unit_natural hf := D.zero_natural D.toCoefficientSystem (D.dmap hf)
  split c := (D.dsplit c).chain
  natural cx cy hf hl hr el er := CochainMap.eq_of_apply_eq fun v =>
    (D.natural cx cy hf hl hr el er v).trans ((D.dmap hl).tensor_apply (D.dmap hr) _).symm
  flip c := CochainMap.eq_of_apply_eq fun v =>
    (D.flip c v).trans (braid_apply _ _ _).symm
  cons {x e} _ _ c eq he := by
    apply CochainMap.eq_of_apply_eq
    intro v
    refine ((D.dtip he).tensor_apply (.id (D.dg x)) (D.split c v)).trans ?_
    erw [D.cons c eq, IsDGMap.tensorMap, bimap_right]
    rfl
  coassoc := by
    intro x a b c ab bc i j p q r s l h d e f g e₁ e₂ e₃
    apply CochainMap.eq_of_apply_eq
    intro v
    let α :=
      CochainMap.map (α_ (underlyingChain (D.dg a)) (underlyingChain (D.dg b))
          (underlyingChain (D.dg c))).hom
    exact (congrArg α ((D.dsplit d).tensor_apply (.id (D.dg c)) (D.split f v))).trans
      ((assoc_apply (D.dg a) (D.dg b) (D.dg c) _).trans
        ((D.coassoc d e f g e₁ e₂ e₃ v).trans
          ((IsDGMap.id (D.dg a)).tensor_apply (D.dsplit e) _).symm))

structure Hom (D E : TensorCoefficients
      J) extends CoefficientSystem.Hom D.toCoefficientSystem E.toCoefficientSystem where
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (v : D.A x) :
    E.split c (app x v) = (dmap a).tensorMap (dmap b) (D.split c v)

variable {D E : TensorCoefficients J}

def Hom.chainDiagram (φ : D.Hom E) : D.chainDiagram ⟶ E.chainDiagram where
  app x := (φ.dmap x).chain
  natural hf := CochainMap.eq_of_apply_eq (φ.natural hf)
  unit he := D.zero_natural E.toCoefficientSystem (φ.dmap _) he he
  split {_ a b} _ _ c := CochainMap.eq_of_apply_eq fun v =>
    (φ.split c v).trans ((φ.dmap a).tensor_apply (φ.dmap b) _).symm

def Hom.id (D : TensorCoefficients J) : D.Hom D where
  app _ := .id ..
  dmap _ := .id _
  natural _ _ := rfl
  split c v := by
    rw [AlgHom.id_apply]
    induction D.split c v using GradedTensor.induction with
    | zero => simp
    | add x y hx hy => rw [map_add,← hx,← hy]
    | tmul => rw [IsDGMap.tensorMap,bimap_tmul]; rfl

end TensorCoefficients

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open GradedTensor

variable {G : Type} [Group G] {L M : SlotSystem J} {O O' : CoordinateRing G}

structure TensorCoefficients.Action (D : TensorCoefficients J) (L : SlotSystem J)
    (O : CoordinateRing G)
    extends CoefficientSystem.Action D.toCoefficientSystem L O where
  act_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (g) (v) :
    D.split c (act x g v) =
      outer _ _ (act a) (act b) (L.part c.fst g, L.part c.snd g) (D.split c v)

abbrev TensorCoefficients.Hom.Equivariant {D E : TensorCoefficients J} (φ : D.Hom E) (u : L.Hom M)
    (α : D.Action L O) (β : E.Action M O') : Prop :=
  φ.toHom.Equivariant u α.toAction β.toAction

def GradedTensor.rotateD {A B C : Type} [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]
    [Ring C] [_root_.Algebra ℂ C]
    (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) (F : DGAlgebra ℂ C) :
    GradedTensor (underlyingGrading (dg D E)) (underlyingGrading F) →ₐ[ℂ] GradedTensor
      (underlyingGrading D) (underlyingGrading (dg E F)) :=
  rotate (underlyingGrading D) (underlyingGrading E) (underlyingGrading F)

namespace CommutativeCoefficients

variable (D : CommutativeCoefficients J) {p : x ⟶ a} {q : x ⟶ b}

def merge (c : Cuts p q) : GradedTensor (D.grading a) (D.grading b) →ₐ[ℂ] D.A x :=
  desc (D.inj c.fst) (D.inj c.snd)
    (fun _ _ _ _ ha hb => D.super x ((D.dinj _).graded ha) ((D.dinj _).graded hb))

theorem dmerge (c : Cuts p q) :
    IsDGMap (GradedTensor.dg (D.dg a) (D.dg b)) (D.dg x) (D.merge c) :=
  desc_dg _ _ _ (D.dinj c.fst) (D.dinj c.snd)

theorem merge_bijective (c : Cuts p q) :
    Function.Bijective (D.merge c) :=
  D.cuts c

theorem merge_tmul (c : Cuts p q) (u : D.A a) (v : D.A b) :
    D.merge c (tmul _ _ u v) = D.inj c.fst u * D.inj c.snd v :=
  rfl

def splitIso (c : Cuts p q) : D.A x ≃ₐ[ℂ] GradedTensor (D.grading a) (D.grading b) :=
  (AlgEquiv.ofBijective (D.merge c) (D.merge_bijective c)).symm

def split (c : Cuts p q) := (D.splitIso c).toAlgHom

theorem dsplit (c : Cuts p q) :
    IsDGMap (D.dg x) (GradedTensor.dg (D.dg a) (D.dg b)) (D.split c) :=
  IsDGMap.symm (e := (D.splitIso c).symm) (D.dmerge c)

theorem split_left (c : Cuts p q) (u : D.A a) :
    D.split c (D.inj c.fst u) = left _ _ u := by
  have h : D.merge c (left _ _ u) = D.inj c.fst u := desc_left ..
  rw [← h]; exact (D.splitIso c).apply_symm_apply (left _ _ u)

theorem split_right (c : Cuts p q) (v : D.A b) :
    D.split c (D.inj c.snd v) = right _ _ v := by
  have h : D.merge c (right _ _ v) = D.inj c.snd v := desc_right ..
  rw [← h]; exact (D.splitIso c).apply_symm_apply (right _ _ v)

theorem split_mul (c : Cuts p q) (u : D.A a) (v : D.A b) :
    D.split c (D.inj c.fst u * D.inj c.snd v) = tmul _ _ u v := by
  rw [map_mul, D.split_left c, D.split_right c, left_right]

@[elab_as_elim]
theorem induction (c : Cuts p q) (v : D.A x) {P : D.A x → Prop}
    (add : ∀ u v, P u → P v → P (u+v))
    (mul : ∀ u v, P u → P v → P (u*v))
    (left : ∀ u, P (D.inj c.fst u)) (right : ∀ v, P (D.inj c.snd v)) :
    P v := by
  obtain ⟨t, rfl⟩ := (D.merge_bijective c).2 v
  induction t using GradedTensor.induction with
  | zero => simpa using left 0
  | add _ _ h k => rw [map_add]; exact add _ _ h k
  | tmul u v => rw [merge_tmul]; exact mul _ _ (left u) (right v)

theorem inj_square {r : a ⟶ z} {s : b ⟶ z}
    (hp : Projects p) (hq : Projects q) (hr : Projects r) (hs : Projects s)
    (e : p ≫ r = q ≫ s) (v : D.A z) :
    D.inj hp (D.inj hr v) = D.inj hq (D.inj hs v) := by
  rw [← D.inj_comp, ← D.inj_comp]
  congr 2

theorem checks (c : Cuts p q) {A : Type} [Ring A] [_root_.Algebra ℂ A]
    {f g : D.A x →ₐ[ℂ] A}
    (left : f.comp (D.inj c.fst) = g.comp (D.inj c.fst))
    (right : f.comp (D.inj c.snd) = g.comp (D.inj c.snd)) :
    f = g := by
  apply AlgHom.ext; intro v
  induction v using D.induction c with
  | add => simp [*]
  | mul => simp [*]
  | left u => exact DFunLike.congr_fun left u
  | right u => exact DFunLike.congr_fun right u

def tensorCoefficients : TensorCoefficients J where
  toCoefficientSystem := D.toCoefficientSystem
  split := D.split
  dsplit := D.dsplit
  natural cx cy hf hl hr el er v := by
    induction v using D.induction cx with
    | add => simp [*]
    | mul => simp [*]
    | left =>
      rw [D.square hf hl cx.fst cy.fst el, D.split_left cy, D.split_left cx,
        IsDGMap.tensorMap, bimap_left]
    | right =>
      rw [D.square hf hr cx.snd cy.snd er, D.split_right cy, D.split_right cx,
        IsDGMap.tensorMap, bimap_right]
  flip c v := by
    induction v using D.induction c with
    | add => simp [*]
    | mul => simp [*]
    | left => rw [D.split_left c,D.split_right c.flip,exchange_left]
    | right => rw [D.split_right c,D.split_left c.flip,exchange_right]
  cons c eq v := by
    subst eq
    simpa only [D.inj_id] using D.split_right c v
  coassoc {x a b c} _ _ _ _ _ _ _ _ _ _ d e f g e₁ e₂ e₃ v := by
    subst e₁; subst e₃
    suffices ((rotateD (D.dg a) (D.dg b) (D.dg c)).comp
        ((D.dsplit d).tensorMap (.id (D.dg c)))).comp (D.split f) =
        ((IsDGMap.id (D.dg a)).tensorMap (D.dsplit e)).comp (D.split g) from
      DFunLike.congr_fun this v
    apply D.checks f
    · apply D.checks d
      · apply AlgHom.ext; intro u
        simp only [AlgHom.comp_apply]
        rw [D.split_left f, ← D.inj_comp, D.split_left g, IsDGMap.tensorMap, bimap_left,
          IsDGMap.tensorMap, bimap_left, D.split_left d]
        exact rotate_left_left (R := underlyingGrading (D.dg a)) (S := underlyingGrading (D.dg b))
          (T := underlyingGrading (D.dg c)) u
      · apply AlgHom.ext; intro u
        simp only [AlgHom.comp_apply]
        rw [D.split_left f, D.inj_square f.fst g.snd d.snd e.fst e₂, D.split_right g,
          IsDGMap.tensorMap, bimap_left, IsDGMap.tensorMap, bimap_right, D.split_right d, D.split_left e]
        exact rotate_left_right (R := underlyingGrading (D.dg a)) (S := underlyingGrading (D.dg b))
          (T := underlyingGrading (D.dg c)) u
    · apply AlgHom.ext; intro u
      simp only [AlgHom.comp_apply]
      rw [D.split_right f, D.inj_comp g.snd e.snd, D.split_right g,
        IsDGMap.tensorMap, IsDGMap.tensorMap, bimap_right, bimap_right, D.split_right e]
      exact rotate_right (R := underlyingGrading (D.dg a)) (S := underlyingGrading (D.dg b))
        (T := underlyingGrading (D.dg c)) u

variable {D E : CommutativeCoefficients J}

def Hom.tensorCoefficients (φ : D.Hom E) : D.tensorCoefficients.Hom E.tensorCoefficients where
  toHom := φ.toHom
  split {x a b} _ _ c v := by
    change D.A x at v
    change E.split c (φ.app x v) = (φ.dmap a).tensorMap (φ.dmap b) (D.split c v)
    induction v using D.induction c with
    | add => simp [*]
    | mul => simp [*]
    | left => rw [φ.inj,E.split_left c,D.split_left c,IsDGMap.tensorMap,bimap_left]
    | right => rw [φ.inj,E.split_right c,D.split_right c,IsDGMap.tensorMap,bimap_right]

def Action.tensorCoefficients (α : D.Action L O) : D.tensorCoefficients.Action L O where
  toAction := α.toAction
  act_split {x a b} _ _ c g v := by
    change D.A x at v
    change D.split c (α.act x g v) =
      outer _ _ (α.act a) (α.act b) (L.part c.fst g, L.part c.snd g) (D.split c v)
    induction v using D.induction c with
    | add => simp [*]
    | mul =>
      rw [(α.equivariantDGA x).acts.mul, map_mul, map_mul,
          ((α.equivariantDGA a).outer (α.equivariantDGA b)).acts.mul]
      congr 1
    | left =>
      rw [α.act_inj, D.split_left c, D.split_left c, left_apply, left_apply, outer_tmul,
          (α.equivariantDGA b).acts.one]
    | right =>
      rw [α.act_inj, D.split_right c, D.split_right c, right_apply, right_apply, outer_tmul,
          (α.equivariantDGA a).acts.one]

end CommutativeCoefficients

end

end OAI.RepresentationTheory.Graded
