import OAI.CategoryTheory.DG.SupportCones
import OAI.RepresentationTheory.Graded.MatrixDiagram
import OAI.RepresentationTheory.Graded.ScalarBimodule

/-!
Scalar matrices define a diagram of categories whose tensor splitting can be tested on single matrix
entries.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex Algebraic OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG
attribute [local instance] DGCat.relativeDK

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {G : Type} [Group G] {O O' : CoordinateRing G}
  {L M : SlotSystem J} {u : L.Hom M}
  {P : MatrixLabels L O} {Q : MatrixLabels M O'}

def TensorCoefficients.scalarMap (D : TensorCoefficients J) :
    (CommutativeCoefficients.scalar J).tensorCoefficients.Hom D where
  app _ := Algebra.ofId ℂ _
  dmap _ := scalarDG_map _
  natural hf x := ((D.map hf).commutes x).symm
  split {x a b} _ _ c v := by
    let g := (scalarDG_map (D.dg a)).tensorMap (scalarDG_map (D.dg b))
    exact ((D.split c).commutes v).trans
      ((g.comp ((CommutativeCoefficients.scalar J).tensorCoefficients.split c)).commutes v).symm

/-- Scalar entries. -/
abbrev unitSystemAction (L : SlotSystem J) (O : CoordinateRing G) :
    (CommutativeCoefficients.scalar J).Action L O :=
  .trivial _ _ _

variable {D E : TensorCoefficients J}

theorem scalarMap_equivariant (u : L.Hom M) (O : CoordinateRing G) (β : D.Action M O') :
    D.scalarMap.Equivariant u (unitSystemAction L O).tensorCoefficients β := by
  intro x g z
  change β.act x g (algebraMap ℂ (D.A x) z) = algebraMap ℂ (D.A x) z
  erw [Algebra.algebraMap_eq_smul_one, map_smul, (β.equivariantDGA x).acts.one]

namespace MatrixLabels

def scalarDiagram (P : MatrixLabels L O) : SplitDiagram J DGCat :=
  (unitSystemAction L O).matrixDiagram P

/-- Put scalars into any system of coefficients. -/
def includeScalars (P : MatrixLabels L O) (α : D.Action L O) :
    P.scalarDiagram ⟶ α.matrixDiagram P :=
  D.scalarMap.matrixDiagram P.id (scalarMap_equivariant _ _ α)

def Hom.scalarDiagram (π : MatrixLabels.Hom u P Q) : P.scalarDiagram ⟶ Q.scalarDiagram :=
  TensorCoefficients.Hom.matrixDiagram (.id _) π
    (α := (unitSystemAction L O).tensorCoefficients) (β :=
        (unitSystemAction M O').tensorCoefficients) (fun _ _ _ => rfl)

/-- Compatibility square. -/
theorem includeScalars_natural (π : MatrixLabels.Hom u P Q) (φ : D.Hom E)
    {α : D.Action L O} {β : E.Action M O'} (h : φ.Equivariant u α β) :
    P.includeScalars α ≫ φ.matrixDiagram π h =
      π.scalarDiagram ≫ Q.includeScalars β := by
  let hu :
      (TensorCoefficients.Hom.id (CommutativeCoefficients.scalar J).tensorCoefficients).Equivariant
        u
    (unitSystemAction L O).tensorCoefficients (unitSystemAction M O').tensorCoefficients := fun _ _ _ => rfl
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  have l := (D.scalarMap.witness_signElement P.id (scalarMap_equivariant _ _ α) x).comp
    (φ.witness_signElement π h x)
  have r :=
    ((TensorCoefficients.Hom.id (CommutativeCoefficients.scalar
            J).tensorCoefficients).witness_signElement π hu x).comp
    (E.scalarMap.witness_signElement Q.id (scalarMap_equivariant _ _ β) x)
  exact l.ext r (fun _ => rfl)
    (CochainMap.eq_of_apply_eq (fun z => (φ.app x).commutes z))
    (fun _ => rfl)

theorem Hom.scalarDiagram_id : P.id.scalarDiagram = 𝟙 _ := by
  let hu :
      (TensorCoefficients.Hom.id (CommutativeCoefficients.scalar J).tensorCoefficients).Equivariant
        L.id
    (unitSystemAction L O).tensorCoefficients (unitSystemAction L O).tensorCoefficients := fun _ _ _ => rfl
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  exact ((TensorCoefficients.Hom.id (CommutativeCoefficients.scalar
          J).tensorCoefficients).witness_signElement P.id hu x).ext
    (.id _) (fun _ => rfl) rfl (fun _ => rfl)

theorem includeScalars_seq (φ : D.Hom E)
    {α : D.Action L O} {β : E.Action L O} (h : φ.Equivariant L.id α β) :
    P.includeScalars α ≫ φ.matrixDiagram P.id h =
      P.includeScalars β := by
  rw [includeScalars_natural, Hom.scalarDiagram_id, Category.id_comp]

theorem includeScalars_full (P : MatrixLabels L O) (α : D.Action L O) (x : J)
    (h : Bijective (algebraMap ℂ (D.A x))) :
    FullyFaithfulOnChains ((P.includeScalars α).app x) :=
  TensorCoefficients.Hom.matrixDiagram_full D.scalarMap P.id (scalarMap_equivariant _ _ α)
    injective_id h

theorem includeScalars_we (P : MatrixLabels L O) (α : D.Action L O)
    (h : ∀ x, Bijective (algebraMap ℂ (D.A x))) :
    WeakEq (P.includeScalars α) :=
  fun x => ⟨(P.includeScalars_full α x (h x)).ff, ess_obj surjective_id⟩

end MatrixLabels

namespace MatrixLabels
open EntryTest

theorem includeScalars_entry (P : MatrixLabels L O) (α : D.Action L O)
    {x : J} {s t : P.Label x} (w : ((P.scalarDiagram.obj x).homComplex s t)) (i : P.idx s)
      (j : P.idx t) :
    α.val P (chainMap (homMap ((P.includeScalars α).app x) s t) w) j i =
      algebraMap ℂ (D.A x) ((unitSystemAction L O).tensorCoefficients.val P w j i) :=
  D.scalarMap.matrixDiagram_entry P.id (scalarMap_equivariant _ _ α) w i j

theorem Hom.scalarDiagram_entry (π : MatrixLabels.Hom u P Q) {x : J} {s t : P.Label x}
    (w : (P.scalarDiagram.obj x).homComplex s t) (i : P.idx s) (j : P.idx t) :
    (unitSystemAction M O').tensorCoefficients.val Q (chainMap (homMap (π.scalarDiagram.app x) s t)
        w) (π.idx _ j) (π.idx _ i) =
      (unitSystemAction L O).tensorCoefficients.val P w j i :=
  TensorCoefficients.Hom.matrixDiagram_entry (.id _) π
    (α := (unitSystemAction L O).tensorCoefficients) (β :=
        (unitSystemAction M O').tensorCoefficients) (fun _ _ _ => rfl) w i j

end MatrixLabels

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

open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.Truncation.SupportCone MonoidalCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

variable {G : Type} [Group G] {L : SlotSystem J} {O : CoordinateRing G}

namespace MatrixLabels

variable (P : MatrixLabels L O)

abbrev scalarHom (s t : P.Label x) := (P.matrixModule s).scalar (P.matrixModule t)

abbrev scalarCategory (x : J) := P.scalarDiagram.obj x

def matrix {s t : P.Label x} :
    (P.scalarCategory x).homComplex s t →ₗ[ℂ] Matrix (P.idx t) (P.idx s) ℂ :=
  (P.scalarHom s t).subtype

theorem matrix_inj {s t : P.Label x} :
    Function.Injective (P.matrix (s := s) (t := t)) :=
  (P.scalarHom s t).subtype_injective

theorem matrix_unit (s : P.Label x) :
    P.matrix ((P.scalarCategory x).unit s) = 1 := rfl

abbrev cut {s t : P.Label x} (i : P.idx s) (j : P.idx t) :
    (P.scalarCategory x).homComplex s t ⟶ 𝟙_ Cochain :=
  (unitSystemAction L O).tensorCoefficients.matrixSplit P i j

theorem concentrated (x : J) : zeroCone.Supported (P.scalarCategory x) := by
  intro s t d u hu hne
  by_contra hd
  apply hne
  apply P.matrix_inj
  rw [map_zero]
  ext j i
  exact scalarDG_vanishes hd ((chainCompatible_map (P.cut i j)).grade hu)

theorem scalarDiagram_map {f : x ⟶ y} (hf : Active f)
    {s t : P.Label x} (u : (P.scalarCategory x).homComplex s t) (i : P.idx s) (j : P.idx t) :
    P.matrix (chainMap ((P.scalarDiagram.map hf).map s t) u) (P.col f j) (P.col f i) =
      P.matrix u j i :=
  (unitSystemAction L O).tensorCoefficients.map_entry P hf u i j

theorem scalarDiagram_segal (h : P.Spanning) : P.scalarDiagram.Segal :=
  (unitSystemAction L O).segal P h

variable {p : x ⟶ a} {q : x ⟶ b}

theorem scalarDiagram_split_bij (c : Cuts p q) : FullyFaithfulOnChains (P.scalarDiagram.split c) :=
  (unitSystemAction L O).split_full P c

theorem scalarDiagram_split_iff (c : Cuts p q)
    {s t : P.Label x} (u : (P.scalarCategory x).homComplex s t)
    (w : (P.scalarCategory a).homComplex (P.tag p s) (P.tag p t))
    (v : (P.scalarCategory b).homComplex (P.tag q s) (P.tag q t)) :
    chainMap ((P.scalarDiagram.split c).map s t) u =
        (product ((P.scalarCategory a).homComplex _ _) ((P.scalarCategory b).homComplex _ _)).e w
          v ↔
    ∀ (i : P.idx s) (j : P.idx t),
      P.matrix u j i = P.matrix w (P.col p j) (P.col p i) *
        P.matrix v (P.col q j) (P.col q i) := by
  have go : ∀ z : (P.scalarCategory x).homComplex s t,
      chainMap ((P.scalarDiagram.split c).map s t) z =
        (product ((P.scalarCategory a).homComplex _ _) ((P.scalarCategory b).homComplex _ _)).e w v →
      ∀ i j, P.matrix z j i = P.matrix w (P.col p j) (P.col p i) *
        P.matrix v (P.col q j) (P.col q i) := by
    intro z e i j
    let d := (CommutativeCoefficients.scalar J).splitIso c
    have h :
        chainMap (P.cut (P.col p i) (P.col p j) ⊗ₘ P.cut (P.col q i) (P.col q j))
          (chainMap ((P.scalarDiagram.split c).map s t) z) = d (P.matrix z j i) :=
      (unitSystemAction L O).tensorCoefficients.split_entry P c z i j
    rw [e] at h
    exact (d.symm_apply_apply _).symm.trans (congrArg d.symm h.symm)
  refine ⟨go u, fun h => ?_⟩
  obtain ⟨z, hz⟩ := (P.scalarDiagram_split_bij c s t).2
    ((product ((P.scalarCategory a).homComplex _ _) ((P.scalarCategory b).homComplex _ _)).e w v)
  have e : u = z := P.matrix_inj (Matrix.ext fun j i => (h i j).trans (go z hz i j).symm)
  rw [e]; exact hz

theorem scalarDiagram_map_cast {f : x ⟶ y} (hf : Active f) {s t : P.Label x}
    {s' t' : P.Label y} (es : P.tag f s = s') (et : P.tag f t = t')
    (u : (P.scalarCategory x).homComplex s t) (i : P.idx s) (j : P.idx t) :
    P.matrix (chainMap (DGCat.on (P.scalarDiagram.map hf) es et) u)
      (P.transportIndex et (P.col f j)) (P.transportIndex es (P.col f i)) = P.matrix u j i := by
  cases es; cases et
  exact P.scalarDiagram_map hf u i j

theorem scalarDiagram_split_cast (c : Cuts p q)
    {s t : P.Label x} (u : (P.scalarCategory x).homComplex s t)
    {sa ta : P.Label a} {sb tb : P.Label b}
    (esa : P.tag p s = sa) (eta : P.tag p t = ta)
    (esb : P.tag q s = sb) (etb : P.tag q t = tb)
    (w : (P.scalarCategory a).homComplex sa ta)
    (v : (P.scalarCategory b).homComplex sb tb) :
    chainMap (DGCat.on (P.scalarDiagram.split c) (x := (sa, sb)) (y := (ta, tb))
      (Prod.ext esa esb) (Prod.ext eta etb)) u =
        (product ((P.scalarCategory a).homComplex _ _) ((P.scalarCategory b).homComplex _ _)).e w
          v ↔
    ∀ (i : P.idx s) (j : P.idx t),
      P.matrix u j i = P.matrix w (P.transportIndex eta (P.col p j))
        (P.transportIndex esa (P.col p i)) *
        P.matrix v (P.transportIndex etb (P.col q j)) (P.transportIndex esb (P.col q i)) := by
  cases esa; cases eta; cases esb; cases etb
  exact P.scalarDiagram_split_iff c u w v

end MatrixLabels

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

open scoped TensorProduct
open MatrixKernel

universe u v

variable {G : Type} [Group G] {O : CoordinateRing G}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {J : Type u} [Category.{v} J] [HasProjections J]
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
    {L : SlotSystem J}

namespace SlotSystem

variable (L)

/-- Coordinates for two-sided kernels. -/
abbrev biCoords (O : CoordinateRing G) (x : J) :=
  (powers O (L.slotsAt x)).prod (powers O (L.slotsAt x))

omit [Group G] in
private theorem part_reg (O : CoordinateRing G) (hp : Projects p) :
    IsRegular (powers O (L.slotsAt x)) (powers O (L.slotsAt a)) (L.part hp) :=
  IsRegular.pi fun i => IsRegular.eval _ (L.sourceSlot hp i)

variable (c : Cuts p q)

private def tensorHom :
    (L.slotsAt x → G) →* (L.slotsAt a → G) × (L.slotsAt b → G) where
  toFun := L.parts c
  map_one' := rfl
  map_mul' _ _ := rfl

private def tensorHom₂ :
    (L.slotsAt x → G) × (L.slotsAt x → G) →*
      ((L.slotsAt a → G) × (L.slotsAt a → G)) × ((L.slotsAt b → G) × (L.slotsAt b → G)) where
  toFun g :=
    ((L.part c.fst g.1, L.part c.fst g.2), (L.part c.snd g.1, L.part c.snd g.2))
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem tensorHom₂_surjective : Function.Surjective (L.tensorHom₂ c (G := G)) := by
  rintro ⟨⟨g, h⟩, ⟨g', h'⟩⟩
  obtain ⟨u, eu⟩ := (L.parts c).surjective (g, g')
  obtain ⟨v, ev⟩ := (L.parts c).surjective (h, h')
  have eu₁ := congrArg Prod.fst eu
  have eu₂ := congrArg Prod.snd eu
  have ev₁ := congrArg Prod.fst ev
  have ev₂ := congrArg Prod.snd ev
  exact ⟨(u, v), Prod.ext (Prod.ext eu₁ ev₁) (Prod.ext eu₂ ev₂)⟩

private theorem tensorReg₂ :
    IsRegular (L.biCoords O x) ((L.biCoords O a).prod (L.biCoords O b))
      (L.tensorHom₂ c) :=
  (((L.part_reg O c.fst).comp IsRegular.fst).pair ((L.part_reg O c.fst).comp IsRegular.snd)).pair
    (((L.part_reg O c.snd).comp IsRegular.fst).pair ((L.part_reg O c.snd).comp IsRegular.snd))

variable (α : RationalRep (L.biCoords O a) V) (β : RationalRep (L.biCoords O b) W)

def tensorAct : RationalRep (L.biCoords O x) (V ⊗[ℂ] W) :=
  (α.outer β).along _ (L.tensorReg₂ c)

end SlotSystem

namespace MatrixLabels

private def viaTensor {H K : Type} [Group H] [Group K] {D : CoordinateRing H} {E : CoordinateRing K}
    (α : RationalRep O V) (β : RationalRep D W)
    (f : K →* G × H) (hf : Function.Surjective f) (hr : IsRegular E (O.prod D) f)
    {A B : MatrixModule O} {A' B' : MatrixModule D} {A'' B'' : MatrixModule E}
    (s : IdentifiesRep f (A.externalTensor A') A'') (t : IdentifiesRep f
        (B.externalTensor B') B'') :
    A.hom B α ⊗[ℂ] A'.hom B' β ≃ₗ[ℂ] A''.hom B'' ((α.outer β).along f hr) :=
  let h : IntertwinesAlong f (α.outer β) ((α.outer β).along f hr) LinearMap.id :=
    fun _ _ => rfl
  (A.tensorHomEquiv B A' B' α β).trans (LinearEquiv.ofBijective (s.map t h)
    (s.map_bijective t h hf Function.bijective_id))

variable (P : MatrixLabels L O) (c : Cuts p q)

private def tensorIdentifiesRep (s : P.Label x) :
    IdentifiesRep (L.tensorHom c)
      ((P.matrixModule (P.tag p s)).externalTensor (P.matrixModule (P.tag q s)))
        (P.matrixModule s) :=
  ⟨(P.splitIndices c s).symm, by
    intro g i j
    obtain ⟨i, rfl⟩ := (P.splitIndices c s).surjective i
    obtain ⟨j, rfl⟩ := (P.splitIndices c s).surjective j
    change (P.matrixModule s).m g ((P.splitIndices c s).symm ((P.splitIndices c s) i))
      ((P.splitIndices c s).symm ((P.splitIndices c s) j)) = _
    rw [(P.splitIndices c s).symm_apply_apply i, (P.splitIndices c s).symm_apply_apply j]
    exact P.m_cuts c g i j⟩

private def tensorFst (s : P.Label x) :
    IdentifiesRep (L.tensorHom₂ c)
      ((P.matrixModule (P.tag p s)).fst.externalTensor (P.matrixModule (P.tag q s)).fst)
        (P.matrixModule s).fst :=
  ⟨(P.splitIndices c s).symm, fun g i j => (P.tensorIdentifiesRep c s).m g.1 i j⟩

private def tensorSnd (s : P.Label x) :
    IdentifiesRep (L.tensorHom₂ c)
      ((P.matrixModule (P.tag p s)).snd.externalTensor (P.matrixModule (P.tag q s)).snd)
        (P.matrixModule s).snd :=
  ⟨(P.splitIndices c s).symm, fun g i j => (P.tensorIdentifiesRep c s).m g.2 i j⟩

section
variable (α : RationalRep (L.biCoords O a) V) (β : RationalRep (L.biCoords O b) W)

def tensorHomEquiv (s t : P.Label x) :
    equivariantMatrices (P.matrixModules a) α (P.tag p s) (P.tag p t) ⊗[ℂ]
    equivariantMatrices (P.matrixModules b) β (P.tag q s) (P.tag q t) ≃ₗ[ℂ]
    equivariantMatrices (P.matrixModules x) (L.tensorAct c α β) s t :=
  viaTensor α β _ (L.tensorHom₂_surjective c) (L.tensorReg₂ c)
    (P.tensorSnd c s) (P.tensorFst c t)

end

variable (s t : P.Label x)

def tensorScalar :
    ScalarIntertwiner (P.matrixModules a) (P.tag p s) (P.tag p t) ⊗[ℂ]
    ScalarIntertwiner (P.matrixModules b) (P.tag q s) (P.tag q t) ≃ₗ[ℂ]
    ScalarIntertwiner (P.matrixModules x) s t :=
  (LinearEquiv.ofBijective (chainMap ((P.scalarDiagram.split c).map s t))
    (P.scalarDiagram_split_bij c s t)).symm

theorem tensorScalar_tmul
    (M : ScalarIntertwiner (P.matrixModules a) (P.tag p s) (P.tag p t))
    (N : ScalarIntertwiner (P.matrixModules b) (P.tag q s) (P.tag q t)) (i j) :
    (P.tensorScalar c s t (M ⊗ₜ[ℂ] N)).val i j =
      M.val (P.col p i) (P.col p j) * N.val (P.col q i) (P.col q j) :=
  (P.scalarDiagram_split_iff c (P.tensorScalar c s t (M ⊗ₜ[ℂ] N)) M N).mp
    ((P.tensorScalar c s t).symm_apply_apply _) j i

@[elab_as_elim] theorem tensorScalar_induction
    {r : ScalarIntertwiner (P.matrixModules x) s t → Prop} (z : ScalarIntertwiner
        (P.matrixModules x) s t)
    (_zero : r 0)
    (tmul : ∀ M N, r (P.tensorScalar c s t (M ⊗ₜ[ℂ] N)))
    (add : ∀ m n, r m → r n → r (m+n)) :
    r z := by
  obtain ⟨z, rfl⟩ := (P.tensorScalar c s t).surjective z
  induction z with
  | tmul => exact tmul _ _
  | add _ _ i j => rw [map_add]; exact add _ _ i j

include c in

theorem sum_splitIndices_col {T : Type} [AddCommMonoid T]
    (f : P.idx (P.tag p s) → P.idx (P.tag q s) → T) :
    ∑ i : P.idx s, f (P.col p i) (P.col q i) = ∑ j, ∑ k, f j k :=
  ((P.splitIndices c s).sum_comp (fun i => f i.1 i.2)).trans (Fintype.sum_prod_type _)

include c in

theorem tensorScalar_sum
    (A : P.idx (P.tag p s) → ℂ) (B : P.idx (P.tag q s) → ℂ)
    (M : P.idx (P.tag p s) → V) (N : P.idx (P.tag q s) → W) :
    ∑ i : P.idx s, (A (P.col p i) * B (P.col q i)) •
      (M (P.col p i) ⊗ₜ[ℂ] N (P.col q i)) =
      (∑ j, A j • M j) ⊗ₜ[ℂ] (∑ k, B k • N k) := by
  rw [P.sum_splitIndices_col c s (fun j k =>
    (A j * B k) • (M j ⊗ₜ[ℂ] N k)), TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, mul_comm]

end MatrixLabels

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

open scoped TensorProduct

universe u v

namespace MatrixKernel
variable {G : Type} [Group G] {O : CoordinateRing G}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

section

variable {I : Type} {X : I → MatrixModule O}
    {M N : I → I → Type}
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]
    [∀ i j, AddCommGroup (N i j)] [∀ i j, Module ℂ (N i j)]

variable (m : ScalarBimodule X M) (e : ∀ i j, N i j ≃ₗ[ℂ] M i j)

/-- Pull back along an equivalence of underlying spaces. -/
def ScalarBimodule.onEquiv : ScalarBimodule X N where
  left {i j k} := ((m.left.compl₂ (e i j).toLinearMap).compr₂
    (e i k).symm.toLinearMap)
  right {i j k} := ((m.right.compl₂ (e j k).toLinearMap).compr₂
    (e i k).symm.toLinearMap)
  left_identityMatrix := by intros; simp [m.left_identityMatrix]
  right_identityMatrix := by intros; simp [m.right_identityMatrix]
  left_compose := by intros; simp [m.left_compose]
  right_compose := by intros; simp [m.right_compose]
  left_right := by intros; simp [m.left_right]

theorem ScalarBimodule.onEquiv_left {i j k} (u : ScalarIntertwiner X j k) (v : N i j) :
    e i k ((m.onEquiv e).left u v) = m.left u (e i j v) :=
  (e i k).apply_symm_apply _

theorem ScalarBimodule.onEquiv_right {i j k} (u : ScalarIntertwiner X i j) (v : N j k) :
    e i k ((m.onEquiv e).right u v) = m.right u (e j k v) :=
  (e i k).apply_symm_apply _

variable {m} {ρ : RationalRep (O.prod O) V} (r : Realization m ρ)

def Realization.onEquiv : Realization (m.onEquiv e) ρ where
  matrix i j := r.matrix i j ∘ₗ (e i j).toLinearMap
  natural :=
    { left := fun f b => by simp [m.onEquiv_left, r.matrix_left]
      right := fun f b => by simp [m.onEquiv_right, r.matrix_right] }
  mem _ := r.mem _
  injective i j := (r.injective i j).comp (e i j).injective
  onto {i j _} h := by
    obtain ⟨a, rfl⟩ := r.onto h
    obtain ⟨b, rfl⟩ := (e i j).surjective a
    exact ⟨b, rfl⟩

end

namespace Realization

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
    {L : SlotSystem J} {P : MatrixLabels L O}
    {M : P.Label a → P.Label a → Type}
    {N : P.Label b → P.Label b → Type}
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]
    [∀ i j, AddCommGroup (N i j)] [∀ i j, Module ℂ (N i j)]
    {α : RationalRep (L.biCoords O a) V} {β : RationalRep (L.biCoords O b) W}
    {m : ScalarBimodule (P.matrixModules a) M} {n : ScalarBimodule (P.matrixModules b) N}

variable (c : Cuts p q) (r : Realization m α) (r' : Realization n β)

private def tensorEquiv (s t : P.Label x) :
    M (P.tag p s) (P.tag p t) ⊗[ℂ]
    N (P.tag q s) (P.tag q t) ≃ₗ[ℂ]
    equivariantMatrices (P.matrixModules x) (L.tensorAct c α β) s t :=
  (TensorProduct.congr (r.matrixEquiv _ _) (r'.matrixEquiv _ _)).trans (P.tensorHomEquiv c α β s t)

def tensorBimodule :
    ScalarBimodule (P.matrixModules x) (fun s t =>
      M (P.tag p s) (P.tag p t) ⊗[ℂ] N (P.tag q s) (P.tag q t)) :=
  (canonicalBimodule (P.matrixModules x) (L.tensorAct c α β)).onEquiv (tensorEquiv c r r')

def tensor : Realization (tensorBimodule c r r') (L.tensorAct c α β) :=
  (canonicalRealization _ _).onEquiv (tensorEquiv c r r')

theorem tensor_tmul (s t : P.Label x)
    (u : M (P.tag p s) (P.tag p t))
    (v : N (P.tag q s) (P.tag q t)) (i j) :
    (tensor c r r').matrix s t (u ⊗ₜ[ℂ] v) i j =
      r.matrix _ _ u (P.col p i) (P.col p j) ⊗ₜ[ℂ]
        r'.matrix _ _ v (P.col q i) (P.col q j) :=
  rfl

theorem tensorBimodule_left (s t k : P.Label x)
    (A : ScalarIntertwiner (P.matrixModules a) (P.tag p t) (P.tag p k))
    (B : ScalarIntertwiner (P.matrixModules b) (P.tag q t) (P.tag q k))
    (u : M (P.tag p s) (P.tag p t))
    (v : N (P.tag q s) (P.tag q t)) :
    (tensorBimodule c r r').left
      (P.tensorScalar c t k (A ⊗ₜ[ℂ] B)) (u ⊗ₜ[ℂ] v) =
      m.left A u ⊗ₜ[ℂ] n.left B v := by
  apply (tensor c r r').injective
  rw [(tensor c r r').matrix_left]
  ext i j
  simp only [Entry.left_apply, tensor_tmul, P.tensorScalar_tmul,
    r.matrix_left, r'.matrix_left]
  exact P.tensorScalar_sum c t
    (A.val (P.col p i)) (B.val (P.col q i))
    (fun h => r.matrix _ _ u h (P.col p j))
    (fun h => r'.matrix _ _ v h (P.col q j))

theorem tensorBimodule_right (s t k : P.Label x)
    (A : ScalarIntertwiner (P.matrixModules a) (P.tag p s) (P.tag p t))
    (B : ScalarIntertwiner (P.matrixModules b) (P.tag q s) (P.tag q t))
    (u : M (P.tag p t) (P.tag p k))
    (v : N (P.tag q t) (P.tag q k)) :
    (tensorBimodule c r r').right
      (P.tensorScalar c s t (A ⊗ₜ[ℂ] B)) (u ⊗ₜ[ℂ] v) =
      m.right A u ⊗ₜ[ℂ] n.right B v := by
  apply (tensor c r r').injective
  rw [(tensor c r r').matrix_right]
  ext i j
  simp only [Entry.right_apply, tensor_tmul, P.tensorScalar_tmul,
    r.matrix_right, r'.matrix_right]
  exact P.tensorScalar_sum c t
    (fun h => A.val h (P.col p j)) (fun h => B.val h (P.col q j))
    (r.matrix _ _ u (P.col p i))
    (r'.matrix _ _ v (P.col q i))

end Realization
end MatrixKernel

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.Truncation.SupportCone MonoidalCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

variable {G : Type} [Group G] {L : SlotSystem J} {O : CoordinateRing G}

namespace MatrixLabels

structure ScalarRealization (P : MatrixLabels L O) (X : SplitDiagram J DGCat) where
  label {x : J} : (X.obj x).Obj → P.Label x
  map_label {x y : J} {f : x ⟶ y} (hf : Active f) (s : (X.obj x).Obj) :
    P.tag f (label s) = label ((X.map hf).obj s)
  left_label {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (s : (X.obj x).Obj) :
    P.tag p (label s) = label ((X.split c).obj s).1
  right_label {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (s : (X.obj x).Obj) :
    P.tag q (label s) = label ((X.split c).obj s).2
  read {x : J} {s t : (X.obj x).Obj} :
    Morita.Cohomology ((X.obj x).homComplex s t) →ₗ[ℂ] Matrix (P.idx (label t)) (P.idx (label s)) ℂ
  mem {x : J} {s t : (X.obj x).Obj} (u : Morita.Cohomology ((X.obj x).homComplex s t)) :
    read u ∈ P.scalarHom (label s) (label t)
  gr {x : J} {s t : (X.obj x).Obj} {u : Morita.Cohomology ((X.obj x).homComplex s t)} {d : Degree} :
    d ≠ 0 → Morita.Homogeneous d u → read u = 0
  unit {x : J} (s : (X.obj x).Obj) : read ((X.obj x).bundled.underlying.one s) = 1
  mul {x : J} {r s t : (X.obj x).Obj}
      (a : (X.obj x).bundled.cohomology s t) (b : (X.obj x).bundled.cohomology r s) :
    read (a ⋄ b) = read a * read b
  map {x y : J} {f : x ⟶ y} (hf : Active f) {s t : (X.obj x).Obj}
      (u : Morita.Cohomology ((X.obj x).homComplex s t)) (i : P.idx (label s)) (j : P.idx (label t)) :
    read (mapH ((X.map hf).map s t) u)
      (P.transportIndex (map_label hf t) (P.col f j)) (P.transportIndex (map_label hf s) (P.col f i)) =
      read u j i
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) {s t : (X.obj x).Obj}
      (u : Morita.Cohomology ((X.obj x).homComplex s t))
      (w : Morita.Cohomology ((X.obj a).homComplex ((X.split c).obj s).1 ((X.split c).obj t).1))
      (v : Morita.Cohomology ((X.obj b).homComplex ((X.split c).obj s).2 ((X.split c).obj t).2))
      (e : mapH ((X.split c).map s t) u = Morita.crossProduct w v)
      (i : P.idx (label s)) (j : P.idx (label t)) :
    read u j i =
      read w (P.transportIndex (left_label c t) (P.col p j)) (P.transportIndex (left_label c s) (P.col p i)) *
      read v (P.transportIndex (right_label c t) (P.col q j)) (P.transportIndex (right_label c s) (P.col q i))

namespace ScalarRealization
variable {P : MatrixLabels L O} {X : SplitDiagram J DGCat} (r : P.ScalarRealization X)

structure FullyFaithful (s t : (X.obj x).Obj) : Prop where
  faithful (u : Morita.Cohomology ((X.obj x).homComplex s t)) : Morita.Homogeneous 0 u → r.read u = 0 → u = 0
  range (m : Matrix _ _ ℂ) (h : m ∈ P.scalarHom (r.label s) (r.label t)) :
    ∃ u, Morita.Homogeneous 0 u ∧ r.read u = m

def arrow {s t : (X.obj x).Obj} : ((X.obj x).homComplex s t).coh ⟶
    (P.scalarCategory x).homComplex (r.label s) (r.label t) where
  map := r.read.codRestrict (P.scalarHom _ _) r.mem
  preservesDegree := by
    intro i u hu
    by_cases e : i = 0
    · subst i; exact (P.concentrated x).zeroCone _
    change (r.read.codRestrict (P.scalarHom _ _) r.mem) u ∈ _
    rw [show (r.read.codRestrict (P.scalarHom _ _) r.mem) u = 0 from Subtype.ext (r.gr e hu)]
    exact Submodule.zero_mem _
  comm u := (map_zero _).trans ((P.concentrated x).differential_eq_zero _).symm

def scalarFunctor (x : J) : Truncation.totalCohomology.obj (X.obj x) ⟶ P.scalarCategory x where
  obj := r.label
  map _ _ := r.arrow
  map_comp x y := P.matrix_inj (r.mul x y)
  map_unit s := P.matrix_inj (r.unit s)

theorem matrix_scalarFunctor {s t : (X.obj x).Obj}
    (u : Morita.Cohomology ((X.obj x).homComplex s t)) :
    P.matrix (chainMap ((r.scalarFunctor x).map s t) u) = r.read u := rfl

theorem scalarFunctor_map {f : x ⟶ y} (hf : Active f) :
    r.scalarFunctor x ≫ P.scalarDiagram.map hf = Truncation.totalCohomology.map (X.map hf) ≫
      r.scalarFunctor y := by
  apply DGCat.hom_ext (r.map_label hf)
  intro s t
  refine (DGCat.on_comp (r.scalarFunctor x) (P.scalarDiagram.map hf) rfl rfl (r.map_label hf s)
      (r.map_label hf t)).symm.trans ?_
  refine CochainMap.eq_of_apply_eq fun u => P.matrix_inj (Matrix.ext fun j i => ?_)
  obtain ⟨j, rfl⟩ :=
    ((P.transportIndex (r.map_label hf t)).surjective.comp (P.col_active hf (r.label t)).2) j
  obtain ⟨i, rfl⟩ :=
    ((P.transportIndex (r.map_label hf s)).surjective.comp (P.col_active hf (r.label s)).2) i
  exact (P.scalarDiagram_map_cast hf (r.map_label hf s) (r.map_label hf t)
    (chainMap ((r.scalarFunctor x).map s t) u) i j).trans (r.map hf u i j).symm

private theorem ext_split {A B C : DGCat} (f : C ⟶ A ⊗ B) (h : DGCat.QuasiFullyFaithful f)
    (s t : C.Obj) {D : Cochain} (l r : (Truncation.totalCohomology.obj C).homComplex s t ⟶ D)
    (e : ∀ u v w, mapH (f.map s t) u = Morita.crossProduct
      (X := A.homComplex (f.obj s).1 (f.obj t).1)
      (Y := B.homComplex (f.obj s).2 (f.obj t).2) v w → chainMap l u = chainMap r u) :
    l = r := by
  let a := LinearEquiv.ofBijective _ (Truncation.TotalCohomology.ff_chain h s t)
  apply CochainMap.eq_of_apply_eq
  intro u
  obtain ⟨x, rfl⟩ := a.symm.surjective u
  change chainMap l _ = chainMap r _
  induction x using Morita.Kunneth.induction with
  | zero => simp only [map_zero]
  | add => simp only [map_add, *]
  | outer v w => exact e _ _ _ (a.apply_symm_apply _)

private theorem delta_outer {A B : DGCat} {i j : A.Obj} {s t : B.Obj}
    (x : Morita.Cohomology (A.homComplex i j)) (y : Morita.Cohomology (B.homComplex s t)) :
    chainMap ((CategoryTheory.Functor.OplaxMonoidal.δ Truncation.totalCohomology A B).map (i, s)
        (j, t)) (Morita.crossProduct x y) =
      (product (A.homComplex i j).coh (B.homComplex s t).coh).e x y := by
  exact congrArg (fun g => chainMap g ((product (A.homComplex i j).coh (B.homComplex s t).coh).e x
        y))
    (DGCat.on_congr (CategoryTheory.Functor.Monoidal.μ_δ Truncation.totalCohomology A B)
      (a := (i, s)) (b := (j, t)) (x := (i, s)) (y := (j, t)) rfl rfl rfl rfl)

theorem scalarFunctor_split (h : X.Segal) {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    r.scalarFunctor x ≫ P.scalarDiagram.split c =
      Truncation.totalCohomology.map (X.split c) ≫ CategoryTheory.Functor.OplaxMonoidal.δ
        Truncation.totalCohomology (X.obj a) (X.obj b) ≫
        (r.scalarFunctor a ⊗ₘ r.scalarFunctor b) := by
  refine DGCat.hom_ext (fun s => congrArg₂ Prod.mk (r.left_label c s) (r.right_label c s)) ?_
  intro s t
  refine (DGCat.on_comp (r.scalarFunctor x) (P.scalarDiagram.split c) rfl rfl
    (congrArg₂ Prod.mk (r.left_label c s) (r.right_label c s)) (congrArg₂ Prod.mk (r.left_label c t) (r.right_label c t))).symm.trans ?_

  refine ext_split (X.split c) (h c).1 s t _ _ ?_

  intro u v w e
  refine ((P.scalarDiagram_split_cast c (chainMap ((r.scalarFunctor x).map s t) u)
    (r.left_label c s) (r.left_label c t) (r.right_label c s) (r.right_label c t)
    (chainMap ((r.scalarFunctor a).map _ _) v) (chainMap ((r.scalarFunctor b).map _ _) w)).mpr (r.split c u v w e)).trans ?_
  exact congrArg (chainMap ((r.scalarFunctor a ⊗ₘ r.scalarFunctor b).map ((X.split c).obj s)
        ((X.split c).obj t)))
    ((congrArg _ e).trans (delta_outer v w)).symm

end ScalarRealization
end MatrixLabels

end

end OAI.RepresentationTheory.Graded
