import OAI.RepresentationTheory.EquivariantMatrices
import OAI.RepresentationTheory.Graded.EntryTests

/-!
Tensor products and diagonal restriction of equivariant matrices, including their maps in degree
zero.
-/

/-! External tensor of matrix categories. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped OAI.CategoryTheory.BigradedDG.Morita
open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {G G' : Type} [Group G] [Group G'] {O : CoordinateRing G} {O' : CoordinateRing G'}
    {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    {F : DGAlgebra ℂ A} {T : DGAlgebra ℂ B} {ρ : RationalRep O A} {σ : RationalRep O' B}

abbrev GradedTensor.outer (R : AlgebraGrading A) (S : AlgebraGrading B) (ρ : RationalRep O A)
    (σ : RationalRep O' B) :
    RationalRep (O.prod O') (GradedTensor R S) :=
  ρ.outer σ

theorem GradedTensor.outer_tmul {R : AlgebraGrading A} {S : AlgebraGrading B} (z : G × G') (a : A)
    (b : B) :
    outer R S ρ σ z (tmul R S a b) = tmul R S (ρ z.1 a) (σ z.2 b) :=
  rfl

theorem EquivariantDGA.outer (h : EquivariantDGA F ρ) (k : EquivariantDGA T σ) :
    EquivariantDGA (GradedTensor.dg F T) (GradedTensor.outer (underlyingGrading F)
        (underlyingGrading T) ρ σ) := by
  refine ⟨h.equivariantComplex.outer k.equivariantComplex, ⟨?_, ?_⟩⟩
  · intro z
    change GradedTensor.outer _ _ ρ σ z (GradedTensor.tmul _ _ 1 1) = _
    rw [GradedTensor.outer_tmul, h.acts.one, k.acts.one]; rfl
  · intro z x y
    induction x using GradedTensor.induction_right with
    | zero => simp
    | add => simp [add_mul, *]
    | on i a b hb =>
      induction y using GradedTensor.induction with
      | zero => simp
      | add => simp [mul_add, *]
      | tmul =>
        rw [GradedTensor.tmul_mul hb, GradedTensor.outer_tmul, GradedTensor.outer_tmul,
            GradedTensor.outer_tmul,
          h.acts.mul, k.acts.mul,
          GradedTensor.tmul_mul (S := underlyingGrading T) ((k.equivariantComplex z.2).grade hb)]
        erw [(h.equivariantComplex z.1).grade.scale]
        rfl

namespace MatrixModule
variable (X Y Z : MatrixModule O) (X' Y' Z' : MatrixModule O')
    (h : EquivariantDGA F ρ) (k : EquivariantDGA T σ)

def gradedTensorHomEquiv (_h : EquivariantDGA F ρ) (_k : EquivariantDGA T σ) :
    X.hom Y ρ ⊗[ℂ] X'.hom Y' σ ≃ₗ[ℂ]
      (X.externalTensor X').hom (Y.externalTensor Y') (GradedTensor.outer (underlyingGrading F)
          (underlyingGrading T) ρ σ) :=
  X.tensorHomEquiv Y X' Y' ρ σ

@[simp] theorem gradedTensorHomEquiv_tmul (M : X.hom Y ρ) (N : X'.hom Y' σ) (i j) :
    (X.gradedTensorHomEquiv Y X' Y' h k (M ⊗ₜ[ℂ] N)).val i j =
      GradedTensor.tmul _ _ (M.val i.1 j.1) (N.val i.2 j.2) :=
  rfl

theorem chainCompatible_gradedTensorHomEquiv :
    ChainCompatible (tensorCx (X.cx Y h.equivariantComplex) (X'.cx Y' k.equivariantComplex))
      ((X.externalTensor X').cx (Y.externalTensor Y') (h.outer k).equivariantComplex)
      (X.gradedTensorHomEquiv Y X' Y' h k).toLinearMap :=
  X.chainCompatible_tensorHomEquiv Y X' Y' h.equivariantComplex k.equivariantComplex

theorem gradedTensorHomEquiv_id :
    X.gradedTensorHomEquiv X X' X' h k (X.ident h.acts ⊗ₜ[ℂ] X'.ident k.acts) =
      (X.externalTensor X').ident (h.outer k).acts := by
  ext p q
  rw [gradedTensorHomEquiv_tmul, ident_val, ident_val, ident_val]
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  have e : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 := Prod.ext_iff
  rw [e]
  obtain ⟨i, j⟩ := p; obtain ⟨i', j'⟩ := q
  by_cases e : i = i' <;> by_cases f : j = j' <;> simp [e, f]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem gradedTensorHomEquiv_comp (M : Y.hom Z ρ) (N : Y'.hom Z' σ)
    (P : X.hom Y ρ) (Q : X'.hom Y' σ)
    {r s : Degree} (hn : N ∈ (Y'.cx Z' k.equivariantComplex).component r) (hp : P ∈
        (X.cx Y h.equivariantComplex).component s) :
    (X.externalTensor X').product (Y.externalTensor Y') (Z.externalTensor Z') (h.outer k).acts
      (Y.gradedTensorHomEquiv Z Y' Z' h k (M ⊗ₜ[ℂ] N)) (X.gradedTensorHomEquiv Y X' Y' h k
          (P ⊗ₜ[ℂ] Q)) =
    CategoryTheory.BigradedDG.koszulSign r s • X.gradedTensorHomEquiv Z X' Z' h k
      (X.product Y Z h.acts M P ⊗ₜ[ℂ] X'.product Y' Z' k.acts N Q) := by
  ext i j
  rw [product_val, Matrix.mul_apply, sum_externalTensor]
  simp only [gradedTensorHomEquiv_tmul, SetLike.val_smul, Matrix.smul_apply, product_val,
      Matrix.mul_apply]
  rw [map_sum (GradedTensor.tmul _ _), LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  erw [GradedTensor.tmul_mul (S := underlyingGrading T) ((mem ..).mp hn i.2 t),
    scale_signElement (L := (underlyingGrading F).toGrading) ((mem ..).mp hp l _), mul_smul_comm,
    map_smul, LinearMap.smul_apply]

end MatrixModule

namespace EquivariantDGA

variable {I J : Type} (L : I → MatrixModule O) (L' : J → MatrixModule O')

abbrev externalFamily (p : I × J) := (L p.1).externalTensor (L' p.2)

open OAI.CategoryTheory.DGCat

def externalTensor (h : EquivariantDGA F ρ) (k : EquivariantDGA T σ)
    (L : I → MatrixModule O) (L' : J → MatrixModule O') :
    CategoryTheory.BigradedDG.Morita.DGFunctor (h.homCategory L ⊠ k.homCategory L')
      ((h.outer k).homCategory (externalFamily L L')) where
  obj := id
  map _ _ := (MatrixModule.chainCompatible_gradedTensorHomEquiv _ _ _ _ h k).map
  map_unit _ := MatrixModule.gradedTensorHomEquiv_id _ _ h k
  map_comp := by
    intro i j l m n
    let U := fun (i j : I × J) =>
      ↥((L i.1).hom (L j.1) ρ) ⊗[ℂ] ↥((L' i.2).hom (L' j.2) σ)
    let b : U j l →ₗ[ℂ] U i j →ₗ[ℂ] U i l := ((h.homCategory L ⊠ k.homCategory L').compPair i j l).e
    change I × J at i j l
    change U j l at m
    change U i j at n
    change ((L i.1).gradedTensorHomEquiv _ (L' i.2) (L' l.2) h k)
        (b m n) =
      MatrixModule.product _ _ _ (h.outer k).acts (MatrixModule.gradedTensorHomEquiv _ _ _ _ h k m)
        (MatrixModule.gradedTensorHomEquiv _ _ _ _ h k n)
    dsimp only [U] at m n b
    refine tensor_ind_right ((L' j.2).cx (L' l.2) k.equivariantComplex).toGrading m
        (by simp) (by intros; simp [*]) ?_
    intro r M N hn
    refine tensor_ind_left ((L i.1).cx (L j.1) h.equivariantComplex).toGrading n
        (by simp) (by intros; simp [*]) ?_
    intro s P Q hp
    rw [MatrixModule.gradedTensorHomEquiv_comp _ _ _ _ _ _ _ _ _ _ _ _ hn hp, ← map_smul]
    apply congrArg
    exact DGCategory.comp_prod (A := (h.homCategory L).toCategory)
      (B := (k.homCategory L').toCategory)
      i j l hn hp M Q

private def backward (D E : CategoryTheory.BigradedDG.Morita.IndexedCategory I)
    (e : ∀ i j, (D.homComplex i j) ≃ₗ[ℂ] (E.homComplex i j))
    (link : ∀ i j, ChainCompatible (D.homComplex i j).cx (E.homComplex i j).cx (e i j).toLinearMap)
    (comp : ∀ i j k x y, e i k ((D.compPair i j k).e x y) =
      (E.compPair i j k).e (e j k x) (e i j y))
    (unit : ∀ i, e i i (D.id i) = E.id i) :
    CategoryTheory.BigradedDG.Morita.DGFunctor E D where
  obj := id
  map i j := (link i j).symm.map
  map_comp := by
    intro i j k x y
    change (e i k).symm ((E.compPair i j k).e x y) =
      (D.compPair i j k).e ((e j k).symm x) ((e i j).symm y)
    apply (e i k).injective
    rw [comp]
    simp
  map_unit i := (congrArg (e i i).symm (unit i).symm).trans ((e i i).symm_apply_apply _)

def splitTensor (h : EquivariantDGA F ρ) (k : EquivariantDGA T σ)
    (L : I → MatrixModule O) (L' : J → MatrixModule O') :
    CategoryTheory.BigradedDG.Morita.DGFunctor ((h.outer k).homCategory (externalFamily L L'))
      (h.homCategory L ⊠ k.homCategory L') :=
  backward _ _ (fun _ _ => MatrixModule.gradedTensorHomEquiv _ _ _ _ h k)
    (fun _ _ => MatrixModule.chainCompatible_gradedTensorHomEquiv ..)
    (fun i j r => (h.externalTensor k L L').map_comp (a := i) (b := j) (c := r))
    (h.externalTensor k L L').map_unit

end EquivariantDGA

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

open scoped OAI.CategoryTheory.BigradedDG.Morita
noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {A : Type} [Ring A] [_root_.Algebra ℂ A] {F : DGAlgebra ℂ A}

namespace GradedTensor
variable {R : AlgebraGrading A}

def merge (hs : R.Supercommutative) : GradedTensor R R →ₐ[ℂ] A :=
  desc (.id ..) (.id ..) hs

@[simp] theorem merge_tmul (hs : R.Supercommutative) (a b : A) :
    merge hs (tmul R R a b) = a * b :=
  desc_tmul (.id ..) (.id ..) (R := R) (S := R) hs a b

theorem merge_dg (hs : (underlyingGrading F).Supercommutative) : IsDGMap (dg F F) F (merge hs) :=
  desc_dg (D := F) (E := F) (.id ..) (.id ..) hs (.id _) (.id _)

end GradedTensor

def diagonal (G : Type) [Group G] : G →* G × G :=
  .prod (.id _) (.id _)

namespace EquivariantDGA

variable {G : Type} [Group G] {O : CoordinateRing G} {ρ : RationalRep O A}
    (h : EquivariantDGA F ρ) (hs : (underlyingGrading F).Supercommutative)

theorem intertwinesAlong_merge (h : EquivariantDGA F ρ)
    (hs : (underlyingGrading F).Supercommutative) :
    IntertwinesAlong (diagonal G) (GradedTensor.outer (underlyingGrading F)
        (underlyingGrading F) ρ ρ) ρ
      (GradedTensor.merge hs).toLinearMap := by
  intro g x
  induction x using GradedTensor.induction with
  | zero => simp
  | add => simp only [map_add, *]
  | tmul =>
    simp only [GradedTensor.outer_tmul, AlgHom.toLinearMap_apply, GradedTensor.merge_tmul,
        h.acts.mul]
    rfl

variable {I J K : Type} {L : I → MatrixModule O} {M : J → MatrixModule O} {N : K → MatrixModule O}

def tensorFunctor (s : I × J → K)
    (e : ∀ p, IdentifiesRep (diagonal G) (externalFamily L M p) (N (s p))) :
    CategoryTheory.BigradedDG.Morita.DGFunctor (h.homCategory L ⊠ h.homCategory M)
      (h.homCategory N) :=
  ((h.outer h).mapHomCategory h s e (GradedTensor.merge_dg hs) (h.intertwinesAlong_merge hs)).comp
    (h.externalTensor h L M)

theorem meet_entry (s : I × J → K)
    (e : ∀ p, IdentifiesRep (diagonal G) (externalFamily L M p) (N (s p)))
    {p q : I × J}
    (x : (L p.1).hom (L q.1) ρ) (y : (M p.2).hom (M q.2) ρ)
    (a b) :
    ((h.tensorFunctor hs s e).map p q (x ⊗ₜ[ℂ] y)).val ((e q).idx a) ((e p).idx b) =
      x.val a.1 b.1 * y.val a.2 b.2 := by
  change (e p).move (e q) (GradedTensor.merge hs).toLinearMap
    (MatrixModule.gradedTensorHomEquiv (L p.1) (L q.1) (M p.2) (M q.2) h h (x ⊗ₜ[ℂ] y)).val
      ((e q).idx a) ((e p).idx b) = _
  simp

end EquivariantDGA

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex Algebraic

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DGCat
  OAI.CategoryTheory.DG EntryTest

variable {G G' : Type} [Group G] [Group G'] {O : CoordinateRing G} {O' : CoordinateRing G'}
    {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    {F : DGAlgebra ℂ A} {T : DGAlgebra ℂ B} {ρ : RationalRep O A} {σ : RationalRep O' B}

    {I J : Type}

namespace EquivariantDGA

abbrev MatrixIndex (L : I → MatrixModule O) := Σ x, (L x).indices

variable (a : EquivariantDGA F ρ) (b : EquivariantDGA T σ)

def entryMap (L : I → MatrixModule O) {x y : I} (i : (L x).indices) (j : (L y).indices) :
    (a.homCategory L).toCategory.homComplex x y ⟶ Cochain.bundle F.toComplex :=
  ((Entry.entry _ j i).comp ((L x).into (L y) a.equivariantComplex)).map

def entryTest (L : I → MatrixModule O) :
    EntryTest (a.homCategory L).toCategory (Cochain.bundle F.toComplex) (MatrixIndex L) where
  indexes x i := x = i.1
  entry := by
    intro x y i j e e'
    exact a.entryMap L (e.symm ▸ i.2) (e'.symm ▸ j.2)
  sep h := Subtype.ext (Matrix.ext fun j i => @h ⟨_, i⟩ ⟨_, j⟩ rfl rfl)

theorem mapHomCategory_witness {k : G' →* G}
    {L : I → MatrixModule O} {L' : J → MatrixModule O'}
    (s : I → J) (e : ∀ i, IdentifiesRep k (L i) (L' (s i)))
    {f : A →ₐ[ℂ] B} (hf : IsDGMap F T f) (h : IntertwinesAlong k ρ σ f.toLinearMap) :
    (a.entryTest L).Witness (b.entryTest L') (a.mapHomCategory b s e hf h) hf.chainCompatible.map
      (fun v => ⟨s v.1, (e _).idx v.2⟩) where
  push hx := congrArg s hx
  full := by
    rintro x ⟨z, j⟩ hz
    change s x = z at hz
    subst z
    obtain ⟨i, rfl⟩ := (e x).idx.surjective j
    exact ⟨⟨x, i⟩, rfl, rfl⟩
  square := by
    intro x y i j hx hy
    change x = _ at hx
    change y = _ at hy
    subst x y
    exact CochainMap.eq_of_apply_eq (fun M => a.mapHomCategory_entry b s e hf h M j.2 i.2)

variable (L : I → MatrixModule O) (L' : J → MatrixModule O')

def splitMatrixIndex (v : MatrixIndex (externalFamily L L')) : MatrixIndex L × MatrixIndex L' :=
  (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)

theorem splitTensor_entry (i j : MatrixIndex (externalFamily L L'))
    (M : (externalFamily L L' i.1).hom (externalFamily L L' j.1)
      (GradedTensor.outer (underlyingGrading F) (underlyingGrading T) ρ σ)) :
    chainMap (a.entryMap L i.2.1 j.2.1 ⊗ₘ b.entryMap L' i.2.2 j.2.2)
      ((a.splitTensor b L L').map i.1 j.1 M) =
      (show TensorProduct ℂ A B from M.val j.2 i.2) := by
  let e := (L i.1.1).gradedTensorHomEquiv (L j.1.1) (L' i.1.2) (L' j.1.2) a b

  have w := MatrixModule.kroneckerEquiv_entry (L i.1.1) (L j.1.1) (L' i.1.2) (L' j.1.2)
    (TensorProduct.map ((L i.1.1).hom (L j.1.1) ρ).subtype
      ((L' i.1.2).hom (L' j.1.2) σ).subtype (e.symm M)) j.2 i.2
  rw [TensorProduct.map_map] at w
  have v := congrArg (fun m : (externalFamily L L' i.1).hom (externalFamily L L' j.1)
    (GradedTensor.outer (underlyingGrading F) (underlyingGrading T) ρ σ) => (show TensorProduct ℂ A B from m.val j.2 i.2))
      (e.apply_symm_apply M)
  exact w.symm.trans v

theorem witness_splitTensor :
    ((a.outer b).entryTest (externalFamily L L')).Witness ((a.entryTest L).tensor (b.entryTest L'))
      (a.splitTensor b L L') (𝟙 (Cochain.bundle F.toComplex ⊗ Cochain.bundle T.toComplex))
      (splitMatrixIndex L L') where
  push hx := ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  full {_ j} hx := ⟨⟨(j.1.1, j.2.1), (j.1.2, j.2.2)⟩, Prod.ext hx.1 hx.2, rfl⟩
  square := by
    intro x y i j hx hy
    change x = _ at hx
    change y = _ at hy
    subst x y
    exact CochainMap.eq_of_apply_eq (a.splitTensor_entry b L L' i j)

variable [Unique I] [∀ x, Unique (L x).indices] {ε : A →ₐ[ℂ] ℂ}

def blankHom (h : IsDGMap F scalarDG ε) :
    (a.homCategory L).toCategory ⟶ 𝟙_ DGCat where
  obj _ := ()
  map x y := (a.entryMap L (default : (L x).indices) (default : (L y).indices)) ≫
    (show Cochain.bundle F.toComplex ⟶ 𝟙_ Cochain from h.chainCompatible.map)
  map_comp := by
    intro x y z M N
    change (L y).hom (L z) ρ at M
    change (L x).hom (L y) ρ at N
    change ε ((M.val * N.val) default default) =
      ε (M.val default default) * ε (N.val default default)
    rw [Matrix.mul_apply, Fintype.sum_unique, map_mul]
  map_unit := by
    intro x
    change ε (((L x).ident a.acts).val default default) = 1
    simp

omit [Unique I] in
theorem witness_blank (h : IsDGMap F scalarDG ε) :
    (a.entryTest L).Witness EntryTest.unit (a.blankHom L h) h.chainCompatible.map
      (fun _ => ()) where
  push _ := True.intro
  full {x _} _ := ⟨⟨x, default⟩, rfl, rfl⟩
  square := by
    rintro x y ⟨u, i⟩ ⟨v, j⟩ hx hy
    change x = u at hx
    change y = v at hy
    subst u v
    obtain rfl : i = default := Subsingleton.elim ..
    obtain rfl : j = default := Subsingleton.elim ..
    rfl

def fullyFaithfulAtZero : 𝟙_ DGCat ⟶ (a.homCategory L).toCategory :=
  TensorUnit.point _ (default : I)

theorem witness_fullyFaithfulAtZero :
    EntryTest.unit.Witness (a.entryTest L) (a.fullyFaithfulAtZero L)
      (scalarDG_map F).chainCompatible.map (fun _ => ⟨default, default⟩) where
  push _ := rfl
  full := by
    rintro x ⟨s, i⟩ w
    change (default : I) = s at w
    subst s
    obtain rfl : i = default := Subsingleton.elim ..
    exact ⟨(), True.intro, rfl⟩
  square := by
    intros
    apply CochainMap.eq_of_apply_eq
    intro z
    change (z • (L default).ident a.acts).val default default = algebraMap ℂ A z
    simp [Algebra.algebraMap_eq_smul_one]

def blankIso (h : IsDGMap F scalarDG ε) (hinj : Function.Injective ε) :
    (a.homCategory L).toCategory ≅ 𝟙_ DGCat where
  hom := a.blankHom L h
  inv := a.fullyFaithfulAtZero L
  hom_inv_id := by
    refine ((a.witness_blank L h).comp (a.witness_fullyFaithfulAtZero L)).ext
      (Witness.id _) ?_ ?_ ?_
    · exact fun _ => @Subsingleton.elim I _ _ _
    · apply CochainMap.eq_of_apply_eq
      intro x
      exact hinj (ε.commutes (ε x))
    · rintro ⟨s, i⟩
      obtain rfl : s = default := Subsingleton.elim ..
      obtain rfl : i = default := Subsingleton.elim ..
      rfl
  inv_hom_id :=
    ((a.witness_fullyFaithfulAtZero L).comp (a.witness_blank L h)).ext (Witness.id _)
      (fun _ => rfl) (CochainMap.eq_of_apply_eq fun z => ε.commutes z) (fun _ => rfl)

end EquivariantDGA

end

end OAI.RepresentationTheory.Graded
