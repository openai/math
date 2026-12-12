import OAI.RepresentationTheory.Graded.MatrixCoefficients
import OAI.RepresentationTheory.Graded.Products
import OAI.RepresentationTheory.Graded.Slots

/-!
Labels and scalar matrices assembled over a system of slots. Graded interchange identifies their
tensor products.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

structure LabelSystem (J : Type u) [Category.{v} J] [HasProjections J] where
  Label (x : J) : Type
  tag {x y : J} (f : x ⟶ y) : Label x → Label y
  tag_id {x : J} (s : Label x) : tag (𝟙 x) s = s
  tag_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) (s : Label x) :
    tag (f ≫ g) s = tag g (tag f s)
  unique_of_empty {x : J} : IsEmpty (Slot x) → Nonempty (Unique (Label x))

structure LabelSystem.Hom (A B : LabelSystem J) where
  app (x : J) : A.Label x → B.Label x
  natural {x y : J} (f : x ⟶ y) (s : A.Label x) :
    app y (A.tag f s) = B.tag f (app x s)

variable {G : Type} [Group G]

abbrev powers (O : CoordinateRing G) (I : Type) : CoordinateRing (I → G) :=
  CoordinateRing.pi (fun _ => O)

structure MatrixLabels (L : SlotSystem J) (O : CoordinateRing G) extends LabelSystem J where
  matrixModule {x : J} : Label x → MatrixModule (powers O (L.slotsAt x))
  col {x y : J} (f : x ⟶ y) {s : Label x} : (matrixModule s).indices → (matrixModule (tag f s)).indices
  col_id {x : J} {s : Label x} (i : (matrixModule s).indices) :
    (⟨_, col (𝟙 x) i⟩ : Σ s : Label x, (matrixModule s).indices) = ⟨s, i⟩
  col_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) {s : Label x} (i : (matrixModule s).indices) :
    (⟨_, col (f ≫ g) i⟩ : Σ s : Label z, (matrixModule s).indices) = ⟨_, col g (col f i)⟩
  col_active {x y : J} {f : x ⟶ y} (hf : Active f) (s : Label x) :
    Function.Bijective (col f (s := s))
  col_cuts {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (s : Label x) :
    Function.Bijective (fun i : (matrixModule s).indices => (col p i, col q i))
  col_blank {x : J} (h : IsEmpty (Slot x)) (s : Label x) :
    Nonempty (Unique (matrixModule s).indices)
  m_active {x y : J} {f : x ⟶ y} (hf : Active f)
      (g : L.slotsAt y → G) {s : Label x} (i j : (matrixModule s).indices) :
    (matrixModule (tag f s)).m g (col f i) (col f j) = (matrixModule s).m (L.pull hf g) i j
  m_cuts {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      (g : L.slotsAt x → G) {s : Label x} (i j : (matrixModule s).indices) :
    (matrixModule s).m g i j =
      (matrixModule (tag p s)).m (L.part c.fst g) (col p i) (col p j) *
      (matrixModule (tag q s)).m (L.part c.snd g) (col q i) (col q j)

namespace MatrixLabels

variable {L : SlotSystem J} {O : CoordinateRing G} (P : MatrixLabels L O)

abbrev idx (s : P.Label x) := (P.matrixModule s).indices

def Index (x : J) := Σ s : P.Label x, P.idx s

def index {s : P.Label x} (i : P.idx s) : P.Index x := ⟨s, i⟩

def indexMap (f : x ⟶ y) (k : P.Index x) : P.Index y := P.index (P.col f k.2)

theorem index_id (k : P.Index x) : P.indexMap (𝟙 x) k = k := P.col_id k.2

theorem index_comp (f : x ⟶ y) (g : y ⟶ z) (k : P.Index x) :
    P.indexMap (f ≫ g) k = P.indexMap g (P.indexMap f k) :=
  P.col_comp f g k.2

def shift {f : x ⟶ y} (hf : Active f) (s : P.Label x) :
    P.idx s ≃ P.idx (P.tag f s) :=
  Equiv.ofBijective _ (P.col_active hf s)

def splitIndices {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (s : P.Label x) :
    P.idx s ≃ P.idx (P.tag p s) × P.idx (P.tag q s) :=
  Equiv.ofBijective _ (P.col_cuts c s)

end MatrixLabels

namespace SlotSystem

structure Hom (L M : SlotSystem J) where
  app (x : J) : L.slotsAt x → M.slotsAt x
  natural {x y : J} (f : x ⟶ y) (s : L.slotsAt x) :
    M.loc f (app x s) = (L.loc f s).map (app y)

variable {L M : SlotSystem J} (u : L.Hom M)

theorem Hom.active {f : x ⟶ y} (hf : Active f) (s : L.slotsAt x) :
    M.targetSlot hf (u.app x s) = u.app y (L.targetSlot hf s) := by
  simpa [L.loc_active hf, M.loc_active hf] using u.natural f s

theorem Hom.projects {p : x ⟶ y} (hp : Projects p) (t : L.slotsAt y) :
    M.sourceSlot hp (u.app y t) = u.app x (L.sourceSlot hp t) := by
  symm; apply (M.loc_projects ..).mp; simp [u.natural]

def id (L : SlotSystem J) : L.Hom L where
  app _ s := s
  natural _ _ := by simp

end SlotSystem

namespace MatrixLabels

variable {L M : SlotSystem J} {O O' : CoordinateRing G}

structure Hom (u : L.Hom M) (P : MatrixLabels L O) (Q : MatrixLabels M O') extends
    LabelSystem.Hom P.toLabelSystem Q.toLabelSystem where
  idx {x : J} (s : P.Label x) : P.idx s ≃ Q.idx (app x s)
  col {x y : J} (f : x ⟶ y) {s : P.Label x} (i : P.idx s) :
    Q.index (Q.col f (idx s i)) = Q.index (idx _ (P.col f i))
  m {x : J} (g : M.slotsAt x → G) {s : P.Label x} (i j : P.idx s) :
    (Q.matrixModule (app x s)).m g (idx s i) (idx s j) =
      (P.matrixModule s).m (g ∘ u.app x) i j

def id (P : MatrixLabels L O) : Hom (SlotSystem.id L) P P where
  app _ s := s
  natural _ _ := rfl
  idx _ := .refl _
  col _ _ _ := rfl
  m _ _ _ _ := rfl

variable (P : MatrixLabels L O)

def transportIndex {s t : P.Label x} (e : s = t) : P.idx s ≃ P.idx t := by
  cases e; exact Equiv.refl _

theorem index_cast {s t : P.Label x} (e : s = t) (i : P.idx s) :
    P.index (P.transportIndex e i) = P.index i := by cases e; rfl

theorem m_cast (g : L.slotsAt x → G) {s t : P.Label x} (e : s = t) (i j : P.idx s) :
    (P.matrixModule t).m g (P.transportIndex e i) (P.transportIndex e j) = (P.matrixModule s).m g i j := by cases e; rfl

theorem index_injective (s : P.Label x) :
    Function.Injective (P.index (s := s)) := by
  intro _ _ h; exact eq_of_heq (Sigma.mk.inj h).2

end MatrixLabels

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

structure DilationCharacter (J : Type u) [Category.{v} J] [HasProjections J] where
  val {x y : J} : (x ⟶ y) → ℂ
  mul {x y z : J} (f : x ⟶ y) (g : y ⟶ z) : val (f ≫ g) = val f * val g
  proj {x y : J} {p : x ⟶ y} : Projects p → val p = 1

def DilationCharacter.none (J : Type u) [Category.{v} J] [HasProjections J] : DilationCharacter J :=
  ⟨fun _ => 1, by simp, by simp⟩

@[simp] theorem DilationCharacter.id (T : DilationCharacter J) (x : J) : T.val (𝟙 x) = 1 :=
  T.proj (Projects.id_mem x)

/-- Product pairing. -/
def pairProduct {U V W : Type} [Ring U] [Ring V] [Ring W]
    [_root_.Algebra ℂ U] [_root_.Algebra ℂ V] [_root_.Algebra ℂ W]
    (f : U →ₐ[ℂ] W) (g : V →ₐ[ℂ] W) :
    U →ₗ[ℂ] V →ₗ[ℂ] W :=
  (LinearMap.mul ℂ W).compl₁₂ f.toLinearMap g.toLinearMap

structure CoefficientSystem (J : Type u) [Category.{v} J] [HasProjections J] where
  A (x : J) : Type
  [ring (x : J) : Ring (A x)]
  [alg (x : J) : _root_.Algebra ℂ (A x)]
  dg (x : J) : DGAlgebra ℂ (A x)
  map {x y : J} {f : x ⟶ y} : Active f → A x →ₐ[ℂ] A y
  dmap {x y : J} {f : x ⟶ y} (hf : Active f) : IsDGMap (dg x) (dg y) (map hf)
  map_id {x : J} (a : A x) : map (Active.id _) a = a
  map_comp {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
      (hf : Active f) (hg : Active g) (a : A x) :
    map (hf.comp hg) a = map hg (map hf a)
  scalar_of_empty {x : J} : IsEmpty (Slot x) → Function.Bijective (algebraMap ℂ (A x))

attribute [instance] CoefficientSystem.ring CoefficientSystem.alg

structure CommutativeCoefficients (J : Type u) [Category.{v} J]
    [HasProjections J] extends CoefficientSystem J where
  super (x : J) : (underlyingGrading (dg x)).Supercommutative
  inj {x y : J} {p : x ⟶ y} : Projects p → A y →ₐ[ℂ] A x
  dinj {x y : J} {p : x ⟶ y} (hp : Projects p) : IsDGMap (dg y) (dg x) (inj hp)
  inj_id {x : J} (a : A x) : inj (Projects.id_mem x) a = a
  inj_comp {x y z : J} {p : x ⟶ y} {q : y ⟶ z}
      (hp : Projects p) (hq : Projects q) (a : A z) :
    inj (Projects.comp_mem p q hp hq) a = inj hp (inj hq a)
  square {x y a b : J} {f : x ⟶ y} {p : x ⟶ a} {q : y ⟶ b} {g : a ⟶ b}
      (hf : Active f) (hg : Active g) (hp : Projects p) (hq : Projects q)
      (e : f ≫ q = p ≫ g) (v : A a) :
    map hf (inj hp v) = inj hq (map hg v)
  cuts {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    Function.Bijective (TensorProduct.lift (pairProduct (inj c.fst) (inj c.snd)))

structure CoefficientSystem.Hom (D E : CoefficientSystem J) where
  app (x : J) : D.A x →ₐ[ℂ] E.A x
  dmap (x : J) : IsDGMap (D.dg x) (E.dg x) (app x)
  natural {x y : J} {f : x ⟶ y} (hf : Active f) (a : D.A x) :
    app y (D.map hf a) = E.map hf (app x a)

structure CommutativeCoefficients.Hom (D E : CommutativeCoefficients
      J) extends CoefficientSystem.Hom D.toCoefficientSystem E.toCoefficientSystem where
  inj {x y : J} {p : x ⟶ y} (hp : Projects p) (a : D.A y) :
    app x (D.inj hp a) = E.inj hp (app y a)

variable {G G' : Type} [Group G] [Group G']

structure CoefficientSystem.Action (D : CoefficientSystem J) (L : SlotSystem J)
    (O : CoordinateRing G) where
  act (x : J) : RationalRep (powers O (L.slotsAt x)) (D.A x)
  equivariantDGA (x : J) : EquivariantDGA (D.dg x) (act x)
  act_map {x y : J} {f : x ⟶ y} (hf : Active f) (g) (a) :
    act y g (D.map hf a) = D.map hf (act x (L.pull hf g) a)

structure CommutativeCoefficients.Action (D : CommutativeCoefficients J) (L : SlotSystem J)
    (O : CoordinateRing G)
    extends D.toCoefficientSystem.Action L O where
  act_inj {x y : J} {p : x ⟶ y} (hp : Projects p) (g) (a) :
    act x g (D.inj hp a) = D.inj hp (act y (L.part hp g) a)

/-- `CommutativeCoefficients` with `EquivariantAlgebra` for powers of group. -/
structure CommutativeCoefficients.SplitAction (D : CommutativeCoefficients J) (L : SlotSystem J)
    (T : DilationCharacter J) (S : DilationGroup G) where
  act (x : J) : RationalRep (powers S.O (L.slotsAt x)) (D.A x)
  equivariantAlgebra (x : J) : (DilationGroup.pi (fun _ => S)).EquivariantAlgebra (D.dg x) (act x)
  act_map {x y : J} {f : x ⟶ y} (hf : Active f) (g) (a) :
    act y g (D.map hf a) =
      D.map hf (act x (S.dilate (T.val f) ∘ L.pull hf g) a)
  act_inj {x y : J} {p : x ⟶ y} (hp : Projects p) (g) (a) :
    act x g (D.inj hp a) = D.inj hp (act y (L.part hp g) a)

variable {O O' : CoordinateRing G} {L M : SlotSystem J} {S : DilationGroup G}
  {S' : DilationGroup G'}
    {T T' : DilationCharacter J}

def CoefficientSystem.Hom.Equivariant {D E : CoefficientSystem J} (φ : D.Hom E) (u : L.Hom M)
    (α : D.Action L O) (β : E.Action M O') : Prop :=
  ∀ x g a, β.act x g (φ.app x a) = φ.app x (α.act x (g ∘ u.app x) a)

abbrev CommutativeCoefficients.Hom.Equivariant {D E : CommutativeCoefficients J} (φ : D.Hom E)
    (u : L.Hom M)
    (α : D.Action L O) (β : E.Action M O') : Prop :=
  φ.toHom.Equivariant u α.toAction β.toAction

def CommutativeCoefficients.Hom.SplitEquivariant {D E : CommutativeCoefficients J} (φ : D.Hom E)
    (w : ∀ x : J, (M.slotsAt x → G') → L.slotsAt x → G)
    (α : D.SplitAction L T S) (β : E.SplitAction M T' S') : Prop :=
  ∀ x g a, β.act x g (φ.app x a) = φ.app x (α.act x (w x g) a)

def CommutativeCoefficients.Action.trivial (D : CommutativeCoefficients J) (L : SlotSystem J)
    (O : CoordinateRing G) :
    D.Action L O where
  act _ := RationalRep.trivial _ _
  equivariantDGA _ := EquivariantDGA.trivial _ _
  act_map _ _ _ := rfl
  act_inj _ _ _ := rfl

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

namespace CommutativeCoefficients

def scalar (J : Type u) [Category.{v} J] [HasProjections J] : CommutativeCoefficients J where
  A _ := ℂ
  dg _ := scalarDG
  map _ := AlgHom.id _ _
  dmap _ := IsDGMap.id _
  map_id _ := rfl
  map_comp _ _ _ := rfl
  scalar_of_empty _ := Function.bijective_id
  super _ := scalarDG_super
  inj _ := AlgHom.id _ _
  dinj _ := IsDGMap.id _
  inj_id _ := rfl
  inj_comp _ _ _ := rfl
  square _ _ _ _ _ _ := rfl
  cuts _ := (TensorProduct.lid ℂ ℂ).bijective

end CommutativeCoefficients

end

end OAI.RepresentationTheory.Graded

/-! Signed Künneth for pairs of pairings. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

section
variable {U V W X Y Z : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

def gradedInterchange (L : Grading ℂ X) (M : Grading ℂ V) :
    ((U ⊗[ℂ] X) ⊗[ℂ] (V ⊗[ℂ] Y)) →ₗ[ℂ] ((U ⊗[ℂ] V) ⊗[ℂ] (X ⊗[ℂ] Y)) :=
  TensorProduct.lift (tensorPair L M (TensorProduct.mk ..) (TensorProduct.mk ..))

theorem gradedInterchange_swap (L : Grading ℂ X) (M : Grading ℂ V)
    (t : (U ⊗[ℂ] X) ⊗[ℂ] (V ⊗[ℂ] Y)) :
    gradedInterchange M L (gradedInterchange L M t) = t := by
  induction t with
  | add => simp [*]
  | tmul a b =>
    induction a using tensor_ind_right L with
    | _zero => simp
    | add => simp [TensorProduct.add_tmul, *]
    | tmul i u x hx =>
      induction b with
      | add => simp [TensorProduct.tmul_add, *]
      | tmul v y =>
        rw [gradedInterchange, gradedInterchange, TensorProduct.lift.tmul, tensor_left _ _ hx]
        simp only [TensorProduct.mk_apply, TensorProduct.lift.tmul, tensor_right _ _ hx,
          ← RationalRep.mul, signElement_sq, RationalRep.one]

theorem gradedInterchange_bijective (L : Grading ℂ X) (M : Grading ℂ V) :
    Function.Bijective (gradedInterchange (U := U) (Y := Y) L M) :=
  ⟨Function.LeftInverse.injective (gradedInterchange_swap L M),
      fun t => ⟨_, gradedInterchange_swap M L t⟩⟩

theorem lift_tensor_eq (L : Grading ℂ X) (M : Grading ℂ V)
    (b : U →ₗ[ℂ] V →ₗ[ℂ] W) (c : X →ₗ[ℂ] Y →ₗ[ℂ] Z) :
    TensorProduct.lift (tensorPair L M b c) =
      TensorProduct.map (TensorProduct.lift b) (TensorProduct.lift c) ∘ₗ gradedInterchange L M := by
  ext u x v y
  simp
  induction x using L.induction with
  | A => simp [TensorProduct.tmul_add,TensorProduct.add_tmul, *]
  | H i x hx => simp [gradedInterchange,tensor_left _ _ hx]

theorem lift_tensor_bijective (L : Grading ℂ X) (M : Grading ℂ V)
    {b : U →ₗ[ℂ] V →ₗ[ℂ] W} {c : X →ₗ[ℂ] Y →ₗ[ℂ] Z}
    (hb : Function.Bijective (TensorProduct.lift b))
    (hc : Function.Bijective (TensorProduct.lift c)) :
    Function.Bijective (TensorProduct.lift (tensorPair L M b c)) := by
  rw [lift_tensor_eq]
  exact (TensorProduct.map_bijective hb hc).comp (gradedInterchange_bijective L M)

end

namespace GradedTensor

variable {U V W X Y Z : Type}
    [Ring U] [Ring V] [Ring W] [Ring X] [Ring Y] [Ring Z]
    [_root_.Algebra ℂ U] [_root_.Algebra ℂ V] [_root_.Algebra ℂ W] [_root_.Algebra ℂ X]
      [_root_.Algebra ℂ Y] [_root_.Algebra ℂ Z]
    {A : AlgebraGrading U} {B : AlgebraGrading V} {C : AlgebraGrading W} {I : AlgebraGrading X}
      {J : AlgebraGrading Y} {K : AlgebraGrading Z}

/-- Pairs of tensor-product squares. -/
theorem pair_bijective (p : GradedTensor A I →ₐ[ℂ] GradedTensor C K)
    (q : GradedTensor B J →ₐ[ℂ] GradedTensor C K)
    (f : U →ₐ[ℂ] W) (g : V →ₐ[ℂ] W) (h : X →ₐ[ℂ] Z) (k : Y →ₐ[ℂ] Z)
    (hg : B.PreservesGrading C g) (hh : I.PreservesGrading K h)
    (hp : ∀ u x, p (tmul _ _ u x) = tmul _ _ (f u) (h x))
    (hq : ∀ v y, q (tmul _ _ v y) = tmul _ _ (g v) (k y))
    (he : Function.Bijective (TensorProduct.lift (pairProduct f g)))
    (he' : Function.Bijective (TensorProduct.lift (pairProduct h k))) :
    Function.Bijective (TensorProduct.lift (pairProduct p q)) := by
  let t : GradedTensor A I →ₗ[ℂ] GradedTensor B J →ₗ[ℂ] GradedTensor C K :=
    tensorPair I.toGrading B.toGrading (pairProduct f g) (pairProduct h k)
  have e : pairProduct p q = t := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    induction a using induction_right with
    | zero => simp
    | add => simp [*]
    | on i u x hx =>
      induction b using induction with
      | zero => simp
      | add => simp [*]
      | tmul v y =>
        change p (tmul _ _ u x) * q (tmul _ _ v y) = _
        rw [hp, hq, tmul_mul (show h x ∈ K.component i from hh hx), ← hg.scale]
        exact (tensor_left (M := B.toGrading) (pairProduct f g) (pairProduct h k) hx u v y).symm
  rw [e]
  exact lift_tensor_bijective I.toGrading B.toGrading he he'

theorem left_bijective (A : AlgebraGrading U) (B : AlgebraGrading V)
    (h : Function.Bijective (algebraMap ℂ V)) :
    Function.Bijective (left A B) := by
  have e := (TensorProduct.map_bijective
    (LinearEquiv.refl ℂ U).bijective
    (show Function.Bijective (Algebra.linearMap ℂ V) from h)).comp
      (TensorProduct.rid ℂ U).symm.bijective
  let f : U → GradedTensor A B :=
    TensorProduct.map (LinearMap.id (R := ℂ)) (Algebra.linearMap ℂ V) ∘
      (TensorProduct.rid ℂ U).symm
  have w (u : U) : left A B u = f u := by
    change tmul A B u 1 = tmul A B u (algebraMap ℂ V 1)
    rw [map_one (algebraMap ℂ V)]
  rw [funext w]; exact e

theorem right_bijective (A : AlgebraGrading U) (B : AlgebraGrading V)
    (h : Function.Bijective (algebraMap ℂ U)) :
    Function.Bijective (right A B) := by
  have e := (TensorProduct.map_bijective
    (show Function.Bijective (Algebra.linearMap ℂ U) from h)
    (LinearEquiv.refl ℂ V).bijective).comp
      (TensorProduct.lid ℂ V).symm.bijective
  let f : V → GradedTensor A B :=
    TensorProduct.map (Algebra.linearMap ℂ U) (LinearMap.id (R := ℂ)) ∘
      (TensorProduct.lid ℂ V).symm
  have w (v : V) : right A B v = f v := by
    change tmul A B 1 v = tmul A B (algebraMap ℂ U 1) v
    rw [map_one (algebraMap ℂ U)]
  rw [funext w]; exact e

theorem scalar_of_scalar (A : AlgebraGrading U) (B : AlgebraGrading V)
    (h : Function.Bijective (algebraMap ℂ U))
    (k : Function.Bijective (algebraMap ℂ V)) :
    Function.Bijective (algebraMap ℂ (GradedTensor A B)) := by
  have w : ⇑(algebraMap ℂ (GradedTensor A B)) = (left A B) ∘ (algebraMap ℂ U) :=
    funext fun z => ((left A B).commutes z).symm
  rw [w]
  exact (left_bijective A B k).comp h

end GradedTensor

end

end OAI.RepresentationTheory.Graded
