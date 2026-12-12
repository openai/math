import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.RepresentationTheory.Graded.TensorCoefficients

/-!
Entrywise comparison of matrix diagrams and their Segal decompositions.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest

structure EntryDiagram (D : SplitDiagram J Cochain) (L I : LabelSystem J) where
  dg (x : J) : Morita.IndexedCategory (L.Label x)
  entryTest (x : J) : EntryTest (dg x).toCategory (D.obj x) (I.Label x)
  map {x y : J} {f : x ⟶ y} (hf : Active f) :
    (dg x).toCategory ⟶ (dg y).toCategory
  map_obj {x y : J} {f : x ⟶ y} (hf : Active f) (s : L.Label x) :
    objMap (map hf) s = L.tag f s
  map_ok {x y : J} {f : x ⟶ y} (hf : Active f) :
    (entryTest x).Witness (entryTest y) (map hf) (D.map hf) (I.tag f)
  unit {x : J} : IsEmpty (Slot x) → ((dg x).toCategory ≅ 𝟙_ DGCat)
  unit_ok {x : J} (e : IsEmpty (Slot x)) :
    (entryTest x).Witness EntryTest.unit (unit e).hom (D.unit e).hom (fun _ => ())
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} :
    Cuts p q → ((dg x).toCategory ⟶ (dg a).toCategory ⊗ (dg b).toCategory)
  split_obj {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (s : L.Label x) :
    objMap (split c) s = (L.tag p s, L.tag q s)
  split_ok {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    (entryTest x).Witness ((entryTest a).tensor (entryTest b))
      (split c) (D.split c) (fun i => (I.tag p i, I.tag q i))

namespace EntryDiagram

variable {D E : SplitDiagram J Cochain} {L I M K : LabelSystem J} (W : EntryDiagram D L I)

def active {f : x ⟶ y} (hf : Active f) (s : L.Label x) : L.Label y :=
  objMap (W.map hf) s

def sides {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (s : L.Label x) :
    L.Label a × L.Label b :=
  objMap (W.split c) s

theorem active_eq {f : x ⟶ y} (hf : Active f) :
    W.active hf = L.tag f := funext (W.map_obj hf)

theorem sides_eq {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (s : L.Label x) :
    W.sides c s = (L.tag p s, L.tag q s) := W.split_obj c s

def diagram : SplitDiagram J DGCat where
  obj x := (W.dg x).toCategory
  map := W.map
  unit := W.unit
  split := W.split
  map_id x :=
    (W.map_ok _).ext (Witness.id _) (fun s => (W.map_obj _ s).trans (L.tag_id s))
      (D.map_id x) (I.tag_id)
  map_comp hf hg :=
    (W.map_ok _).ext ((W.map_ok hf).comp (W.map_ok hg))
      (fun s => (W.map_obj _ s).trans ((L.tag_comp _ _ s).trans
        (((W.map_obj hg _).trans (congrArg _ (W.map_obj hf s))).symm)))
      (D.map_comp hf hg) (I.tag_comp _ _)
  unit_natural hf hx hy :=
    ((W.map_ok hf).comp (W.unit_ok hy)).ext (W.unit_ok hx) (fun _ => rfl)
      (D.unit_natural hf hx hy) (fun _ => rfl)
  flip c :=
    (W.split_ok c.flip).ext ((W.split_ok c).comp (beta ..))
      (fun s => (W.split_obj c.flip s).trans (congrArg Prod.swap (W.split_obj c s).symm))
      (D.flip c) (fun _ => rfl)
  natural := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ cx cy hf hl hr el er
    refine ((W.map_ok hf).comp (W.split_ok cy)).ext
      ((W.split_ok cx).comp ((W.map_ok hl).tensor (W.map_ok hr))) ?_
      (D.natural cx cy hf hl hr el er) ?_
    · intro s
      change W.sides cy (W.active hf s) = Prod.map (W.active hl) (W.active hr) (W.sides cx s)
      simp only [sides_eq, active_eq, Prod.map_apply, ← L.tag_comp, el, er]
    · intro i; simp only [Function.comp_apply, Prod.map_apply, ← I.tag_comp, el, er]
  cons := by
    intro _ _ p q c eq he
    subst q
    refine ((W.split_ok c).comp ((W.unit_ok he).tensor (Witness.id _))).ext
      (EntryTest.cons _) ?_ (D.cons c rfl he) ?_
    · intro s
      change ((), (W.sides c s).2) = ((), s)
      simp only [sides_eq, L.tag_id]
    · intro i; change ((), I.tag (𝟙 _) i) = _; rw [I.tag_id]
  coassoc := by
    intro x a b c ab bc i j p q r s l h d e f g e₁ e₂ e₃
    refine ((W.split_ok f).comp
      (((W.split_ok d).tensor (Witness.id _)).comp (EntryTest.assoc ..))).ext
      ((W.split_ok g).comp ((Witness.id _).tensor (W.split_ok e))) ?_
      (D.coassoc d e f g e₁ e₂ e₃) ?_
    · intro v
      change ((W.sides d (W.sides f v).1).1,
          (W.sides d (W.sides f v).1).2,
          (W.sides f v).2) = ((W.sides g v).1, W.sides e (W.sides g v).2)
      simp only [sides_eq, ← L.tag_comp, e₁, e₂, e₃]
    · intro v
      simp only [Function.comp_apply, Prod.map_apply, id_eq, ← I.tag_comp, e₁, e₂, e₃]

variable (V : EntryDiagram E M K)

def letter (d : D ⟶ E) (u : L.Hom M) (i : I.Hom K)
    (φ : ∀ x, (W.dg x).toCategory ⟶ (V.dg x).toCategory)
    (obj : ∀ x s, objMap (φ x) s = u.app x s)
    (ok : ∀ x, (W.entryTest x).Witness (V.entryTest x) (φ x) (d.app x) (i.app x)) :
    W.diagram ⟶ V.diagram where
  app := φ
  natural {x y _} hf :=
    ((W.map_ok hf).comp (ok y)).ext ((ok x).comp (V.map_ok hf))
      (fun s => ((obj y _).trans (congrArg _ (W.map_obj hf s))).trans
        ((u.natural _ s).trans (((V.map_obj hf _).trans (congrArg _ (obj x s))).symm)))
      (d.natural hf) (i.natural _)
  unit he := ((ok _).comp (V.unit_ok he)).ext (W.unit_ok he)
    (fun _ => rfl) (d.unit he) (fun _ => rfl)
  split {x a b p q} c := by
    refine ((ok _).comp (V.split_ok c)).ext ((W.split_ok c).comp ((ok a).tensor (ok b)))
      ?_ (d.split c) ?_
    · intro s
      let f (x : J) (s : L.Label x) : M.Label x := objMap (φ x) s
      have e : f = u.app := funext (fun x => funext (obj x))
      change V.sides c (f x s) = Prod.map (f a) (f b) (W.sides c s)
      simp only [e, sides_eq, Prod.map_apply, u.natural]
    · intro j
      simp only [Function.comp_apply, Prod.map_apply, i.natural]

end EntryDiagram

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

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest

variable {G : Type} [Group G] {L M : SlotSystem J} {O O' : CoordinateRing G}
    {P : MatrixLabels L O} {Q : MatrixLabels M O'} {u : L.Hom M}
    {D E : TensorCoefficients J} {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

def preHom {V W : Type} (t : V → W) : (W → G) →* (V → G) where
  toFun g := g ∘ t
  map_one' := rfl
  map_mul' _ _ := rfl

namespace SlotSystem

abbrev pullHom (L : SlotSystem J) (hf : Active f) : (L.slotsAt y → G) →* (L.slotsAt x → G) :=
  preHom (L.targetSlot hf)

def combineSlots (L : SlotSystem J) (c : Cuts p q) :
    (L.slotsAt a → G) × (L.slotsAt b → G) →* (L.slotsAt x → G) :=
  (MulEquiv.toMonoidHom (MulEquiv.symm ⟨L.parts c, fun _ _ => rfl⟩))

@[simp] theorem together_parts (L : SlotSystem J) (c : Cuts p q) (g : L.slotsAt x → G) :
    L.combineSlots c (L.parts c g) = g :=
  (L.parts c).symm_apply_apply g

theorem together_bijective (L : SlotSystem J) (c : Cuts p q) :
    Function.Bijective (L.combineSlots c (G := G)) :=
  (L.parts c).symm.bijective

end SlotSystem

namespace MatrixLabels
variable (P)

abbrev indexSystem : LabelSystem J where
  Label := P.Index
  tag := P.indexMap
  tag_id := P.index_id
  tag_comp := P.index_comp
  unique_of_empty {x} hx := by
    let := (P.unique_of_empty hx).some
    let (s : P.Label x) := (P.col_blank hx s).some
    refine ⟨{ default := ⟨default, default⟩, uniq := ?_ }⟩
    rintro ⟨s, i⟩
    obtain rfl : s = default := Subsingleton.elim ..
    obtain rfl : i = default := Subsingleton.elim ..
    rfl

abbrev matrixModules (x : J) : P.Label x → MatrixModule (powers O (L.slotsAt x)) := P.matrixModule

def activeIdentifiesRep (hf : Active f) (s : P.Label x) :
    IdentifiesRep (L.pullHom hf) (P.matrixModule s) (P.matrixModule (P.tag f s)) :=
  ⟨P.shift hf s, fun g => P.m_active hf g⟩

def splitIdentifiesRep (c : Cuts p q) (s : P.Label x) :
    IdentifiesRep (L.combineSlots c) (P.matrixModule s)
      (EquivariantDGA.externalFamily (P.matrixModules a) (P.matrixModules b) (P.tag p s,
            P.tag q s)) :=
  ⟨P.splitIndices c s, by
    intro g i j
    obtain ⟨g, rfl⟩ := (L.parts c).surjective g
    rw [L.together_parts]
    exact (P.m_cuts c g i j).symm⟩

variable {P}

abbrev Hom.indexSystem (π : MatrixLabels.Hom u P Q) : P.indexSystem.Hom Q.indexSystem where
  app _ i := Q.index (π.idx i.1 i.2)
  natural f i := (π.col f i.2).symm

def Hom.identifiesRep (π : MatrixLabels.Hom u P Q) (s : P.Label x) :
    IdentifiesRep (preHom (u.app x)) (P.matrixModule s) (Q.matrixModule (π.app x s)) :=
  ⟨π.idx s, fun g => π.m g⟩

end MatrixLabels

namespace TensorCoefficients.Action

variable (α : D.Action L O)

theorem intertwinesAlong_map (hf : Active f) :
    IntertwinesAlong (L.pullHom hf) (α.act x) (α.act y) (D.map hf).toLinearMap :=
  fun g v => (α.act_map hf g v).symm

theorem intertwinesAlong_split (c : Cuts p q) :
    IntertwinesAlong (L.combineSlots c) (α.act x)
      (GradedTensor.outer _ _ (α.act a) (α.act b)) (D.split c).toLinearMap := by
  intro g v
  obtain ⟨g, rfl⟩ := (L.parts c).surjective g
  rw [L.together_parts]
  exact α.act_split c g v

variable (P)

abbrev dg (x : J) : Morita.IndexedCategory (P.Label x) :=
  (α.equivariantDGA x).homCategory (P.matrixModules x)

abbrev matrixCategory (x : J) : DGCat := (α.dg P x).toCategory

abbrev entryTest (x : J) :
    EntryTest (α.matrixCategory P x) (underlyingChain (D.dg x)) (P.Index x) :=
  (α.equivariantDGA x).entryTest (P.matrixModules x)

def bridge (hf : Active f) : α.matrixCategory P x ⟶ α.matrixCategory P y :=
  (α.equivariantDGA x).mapHomCategory (α.equivariantDGA y) (P.tag f) (P.activeIdentifiesRep hf)
    (D.dmap hf) (α.intertwinesAlong_map hf)

theorem witness_bridge (hf : Active f) :
    (α.entryTest P x).Witness (α.entryTest P y)
      (α.bridge P hf) (D.dmap hf).chain (P.indexMap f) :=
  (α.equivariantDGA x).mapHomCategory_witness (α.equivariantDGA y) (P.tag f)
    (P.activeIdentifiesRep hf)
    (D.dmap hf) (α.intertwinesAlong_map hf)

abbrev pairMatrixCategory (a b : J) : DGCat :=
  (((α.equivariantDGA a).outer (α.equivariantDGA b)).homCategory (EquivariantDGA.externalFamily
        (P.matrixModules a) (P.matrixModules b))).toCategory

def splitHom (c : Cuts p q) : α.matrixCategory P x ⟶ α.pairMatrixCategory P a b :=
  (α.equivariantDGA x).mapHomCategory ((α.equivariantDGA a).outer (α.equivariantDGA b))
    (fun s => (P.tag p s, P.tag q s)) (P.splitIdentifiesRep c) (D.dsplit c)
      (α.intertwinesAlong_split c)

abbrev splitTensor (a b : J) :
    α.pairMatrixCategory P a b ⟶ α.matrixCategory P a ⊗ α.matrixCategory P b :=
  (α.equivariantDGA a).splitTensor (α.equivariantDGA b) (P.matrixModules a) (P.matrixModules b)

def fork (c : Cuts p q) : α.matrixCategory P x ⟶ α.matrixCategory P a ⊗ α.matrixCategory P b :=
  α.splitHom P c ≫ α.splitTensor P a b

theorem witness_fork (c : Cuts p q) :
    (α.entryTest P x).Witness ((α.entryTest P a).tensor (α.entryTest P b))
      (α.fork P c) (D.dsplit c).chain (fun i => (P.indexMap p i, P.indexMap q i)) :=
  ((α.equivariantDGA x).mapHomCategory_witness ((α.equivariantDGA a).outer (α.equivariantDGA b))
    (fun s => (P.tag p s, P.tag q s)) (P.splitIdentifiesRep c) (D.dsplit c) (α.intertwinesAlong_split c)).comp
    ((α.equivariantDGA a).witness_splitTensor (α.equivariantDGA b) (P.matrixModules a)
        (P.matrixModules b))

def unit (hx : IsEmpty (Slot x)) : α.matrixCategory P x ≅ 𝟙_ DGCat :=
  letI := (P.unique_of_empty hx).some
  letI (s : P.Label x) := (P.col_blank hx s).some
  (α.equivariantDGA x).blankIso (P.matrixModules x) (D.dtip hx) (D.emptyEquiv hx).injective

theorem witness_unit (hx : IsEmpty (Slot x)) :
    (α.entryTest P x).Witness EntryTest.unit (α.unit P hx).hom (D.zeroIso hx).hom (fun _ => ()) :=
  letI := (P.unique_of_empty hx).some
  letI (s : P.Label x) := (P.col_blank hx s).some
  (α.equivariantDGA x).witness_blank (P.matrixModules x) (D.dtip hx)

def entryDiagram : EntryDiagram D.chainDiagram P.toLabelSystem P.indexSystem where
  dg := α.dg P
  entryTest := α.entryTest P
  map := α.bridge P
  map_obj _ _ := rfl
  map_ok := α.witness_bridge P
  unit := α.unit P
  unit_ok := α.witness_unit P
  split := α.fork P
  split_obj _ _ := rfl
  split_ok := α.witness_fork P

def matrixDiagram : SplitDiagram J DGCat :=
  (α.entryDiagram P).diagram

end TensorCoefficients.Action

namespace TensorCoefficients.Hom

variable {α : D.Action L O} {β : E.Action M O'} (φ : D.Hom E)
    (π : MatrixLabels.Hom u P Q) (h : φ.Equivariant u α β)

include h in
theorem intertwinesAlong (x : J) :
    IntertwinesAlong (preHom (u.app x)) (α.act x) (β.act x) (φ.app x).toLinearMap :=
  fun g v => (h x g v).symm

def signElement (x : J) : α.matrixCategory P x ⟶ β.matrixCategory Q x :=
  (α.equivariantDGA x).mapHomCategory (β.equivariantDGA x) (π.app x) π.identifiesRep (φ.dmap x)
    (φ.intertwinesAlong h x)

theorem witness_signElement (x : J) :
    (α.entryTest P x).Witness (β.entryTest Q x)
      (φ.signElement π h x) (φ.dmap x).chain (π.indexSystem.app x) :=
  (α.equivariantDGA x).mapHomCategory_witness (β.equivariantDGA x) (π.app x) π.identifiesRep
    (φ.dmap x) (φ.intertwinesAlong h x)

def matrixDiagram : α.matrixDiagram P ⟶ β.matrixDiagram Q :=
  (α.entryDiagram P).letter (β.entryDiagram Q) φ.chainDiagram π.toHom π.indexSystem
    (φ.signElement π h) (fun _ _ => rfl) (φ.witness_signElement π h)

end TensorCoefficients.Hom

namespace TensorCoefficients.Action
variable (P) (α : D.Action L O)

abbrev hom (s t : P.Label x) := (P.matrixModule s).hom (P.matrixModule t) (α.act x)

abbrev matrixSplit {s t : P.Label x} (i : P.idx s) (j : P.idx t) :
    (α.matrixCategory P x).homComplex s t ⟶ underlyingChain (D.dg x) :=
  (α.equivariantDGA x).entryMap (P.matrixModules x) i j

abbrev val {s t : P.Label x} (u : (α.matrixCategory P x).homComplex s t) :
    (P.matrixModule s).mats (P.matrixModule t) (D.A x) :=
  (show α.hom P s t from u).val

theorem map_entry (hf : Active f) {s t : P.Label x}
    (w : α.hom P s t) (i : P.idx s) (j : P.idx t) :
    α.val P (chainMap (homMap ((α.matrixDiagram P).map hf) s t) w) (P.col f j) (P.col f i) =
      D.map hf (w.val j i) :=
  congrArg (fun l => chainMap l w)
    (@Witness.square _ _ _ _ _ _ _ _ _ _ _ (α.witness_bridge P hf)
      s t (P.index i) (P.index j) rfl rfl)

theorem split_entry (c : Cuts p q) {s t : P.Label x}
    (w : α.hom P s t) (i : P.idx s) (j : P.idx t) :
    chainMap (α.matrixSplit P (P.col p i) (P.col p j) ⊗ₘ α.matrixSplit P (P.col q i) (P.col q j))
      (chainMap (homMap ((α.matrixDiagram P).split c) s t) w) = D.split c (w.val j i) :=
  congrArg (fun l => chainMap l w)
    (@Witness.square _ _ _ _ _ _ _ _ _ _ _ (α.witness_fork P c)
      s t (P.index i) (P.index j) rfl rfl)

end TensorCoefficients.Action

theorem TensorCoefficients.Hom.matrixDiagram_entry {α : D.Action L O} {β : E.Action M O'}
    (φ : D.Hom E) (π : MatrixLabels.Hom u P Q) (h : φ.Equivariant u α β)
    {s t : P.Label x} (w : α.hom P s t) (i : P.idx s) (j : P.idx t) :
    β.val Q (chainMap (homMap ((φ.matrixDiagram π h).app x) s t) w) (π.idx t j) (π.idx s i) =
      φ.app x (w.val j i) :=
  congrArg (fun l => chainMap l w)
    (@Witness.square _ _ _ _ _ _ _ _ _ _ _ (φ.witness_signElement π h x)
      s t (P.index i) (P.index j) rfl rfl)

abbrev CommutativeCoefficients.Action.matrixDiagram {D : CommutativeCoefficients J}
    (α : D.Action L O) (P : MatrixLabels L O) :=
  α.tensorCoefficients.matrixDiagram P

abbrev CommutativeCoefficients.Hom.matrixDiagram {D E : CommutativeCoefficients J}
    {α : D.Action L O} {β : E.Action M O'}
    (φ : D.Hom E) (π : MatrixLabels.Hom u P Q) (h : φ.Equivariant u α β) :
    α.matrixDiagram P ⟶ β.matrixDiagram Q :=
  φ.tensorCoefficients.matrixDiagram π h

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

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest

attribute [local instance] DGCat.relativeDK

variable {G : Type} [Group G] {L M : SlotSystem J} {O O' : CoordinateRing G}
    {P : MatrixLabels L O} {Q : MatrixLabels M O'} {u : L.Hom M}
    {D E : TensorCoefficients J} {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

def powerRed (r : Reductive O) (I : Type) : Reductive (powers O I) :=
  Reductive.pi (fun _ => r)

def FullyFaithfulOnChains {A B : DGCat} (f : A ⟶ B) : Prop :=
  ∀ x y, Function.Bijective (chainMap (homMap f x y))

theorem quasi_bij {A B : Cochain} {f : A ⟶ B}
    (h : Function.Bijective (chainMap f)) : CochainMap.QuasiIso f := by
  let e := LinearEquiv.ofBijective (chainMap f) h
  let k : Iso A.cx B.cx :=
    ⟨f, (ChainCompatible.symm (f := e) (chainCompatible_map f)).map, e.symm_apply_apply, e.apply_symm_apply⟩
  exact k.quasiIso

theorem FullyFaithfulOnChains.ff {A B : DGCat} {f : A ⟶ B} (h : FullyFaithfulOnChains f) :
    DGCat.QuasiFullyFaithful f :=
  fun x y => quasi_bij (h x y)

theorem FullyFaithfulOnChains.comp {A B C : DGCat} {f : A ⟶ B} {g : B ⟶ C}
    (hf : FullyFaithfulOnChains f) (hg : FullyFaithfulOnChains g) : FullyFaithfulOnChains (f ≫ g) :=
  fun x y => (hg (objMap f x) (objMap f y)).comp (hf x y)

theorem ess_obj {A B : DGCat} {f : A ⟶ B} (s : Function.Surjective (objMap f)) :
    DGCat.EssSurjH₀ f := by
  intro y
  obtain ⟨x, rfl⟩ := s y
  exact ⟨x, ⟨DGCat.HCategory.toIso (a := ⟨objMap f x⟩) (.refl _)⟩⟩

theorem pre_surj {V W : Type} {t : V → W} (i : Function.Injective t) :
    Function.Surjective (preHom t (G := G)) :=
  fun g => ⟨Function.extend t g 1, funext (i.extend_apply g 1)⟩

namespace TensorCoefficients.Action

variable (P) (α : D.Action L O)

theorem map_full (hf : Active f) (i : Function.Injective (L.targetSlot hf))
    (q : Function.Bijective (D.map hf)) :
    FullyFaithfulOnChains ((α.matrixDiagram P).map hf) :=
  fun s t => (P.activeIdentifiesRep hf s).map_bijective (P.activeIdentifiesRep hf t)
    (α.intertwinesAlong_map hf) (pre_surj i) q

theorem splitTensor_full (a b : J) : FullyFaithfulOnChains (α.splitTensor P a b) :=
  fun s t => ((P.matrixModule s.1).gradedTensorHomEquiv (P.matrixModule t.1) (P.matrixModule s.2)
      (P.matrixModule t.2)
    (α.equivariantDGA a) (α.equivariantDGA b)).symm.bijective

theorem split_full (c : Cuts p q) (e : Function.Bijective (D.split c)) :
    FullyFaithfulOnChains ((α.matrixDiagram P).split c) := by
  have h : FullyFaithfulOnChains (α.splitHom P c) := fun s t =>
    (P.splitIdentifiesRep c s).map_bijective (P.splitIdentifiesRep c t)
      (α.intertwinesAlong_split c) (L.together_bijective c).2 e
  exact h.comp (α.splitTensor_full P a b)

end TensorCoefficients.Action

def LabelSystem.Spanning (A : LabelSystem J) : Prop :=
  ∀ ⦃x a b : J⦄ {p : x ⟶ a} {q : x ⟶ b}, Cuts p q →
    Function.Surjective (fun s => (A.tag p s, A.tag q s))

namespace CommutativeCoefficients.Action

variable (P) {D : CommutativeCoefficients J} (α : D.Action L O)

theorem split_full (c : Cuts p q) : FullyFaithfulOnChains ((α.matrixDiagram P).split c) :=
  α.tensorCoefficients.split_full P c (D.splitIso c).bijective

theorem segal (span : P.Spanning) : (α.matrixDiagram P).Segal :=
  fun _ _ _ _ _ c => ⟨(α.split_full P c).ff, ess_obj (span c)⟩

end CommutativeCoefficients.Action

namespace TensorCoefficients.Hom
variable {α : D.Action L O} {β : E.Action M O'} (φ : D.Hom E)
    (π : MatrixLabels.Hom u P Q) (h : φ.Equivariant u α β)

theorem matrixDiagram_full (i : Function.Injective (u.app x))
    (e : Function.Bijective (φ.app x)) : FullyFaithfulOnChains ((φ.matrixDiagram π h).app x) :=
  fun s t => (π.identifiesRep s).map_bijective (π.identifiesRep t) (φ.intertwinesAlong h x)
    (pre_surj i) e

theorem matrixDiagram_ff (r : Reductive O) (r' : Reductive O')
    (i : Function.Injective (u.app x))
    (e : (φ.dmap x).chainCompatible.map.QuasiIso) : DGCat.QuasiFullyFaithful
      ((φ.matrixDiagram π h).app x) :=
  fun s t => (π.identifiesRep s).quasi (π.identifiesRep t) (α.equivariantDGA x).equivariantComplex
    (β.equivariantDGA x).equivariantComplex (φ.intertwinesAlong h x) (φ.dmap x).chainCompatible
      (powerRed r _) (powerRed r' _)
    (pre_surj i) e

theorem matrixDiagram_we (r : Reductive O) (r' : Reductive O')
    (i : ∀ x, Function.Injective (u.app x)) (s : ∀ x, Function.Surjective (π.app x))
    (e : ∀ x, (φ.dmap x).chainCompatible.map.QuasiIso) : WeakEq (φ.matrixDiagram π h) :=
  fun x => ⟨φ.matrixDiagram_ff π h r r' (i x) (e x), ess_obj (s x)⟩

end TensorCoefficients.Hom

end

end OAI.RepresentationTheory.Graded
