import OAI.RepresentationTheory.Graded.DiagramRealization
import OAI.RepresentationTheory.Graded.ScalarDiagram

/-!
Equivariant matrix systems reflect the depth, regularity and Segal conditions on diagrams.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.SquareZero hiding SplitsWeight

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {G : Type} [Group G] {O : CoordinateRing G} {L : SlotSystem J}
    {D : TensorCoefficients J} {α : D.Action L O} {K : KernelSystem α} {P : MatrixLabels L O}
    {x y z a b : J} {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

local notation "A" => α.matrixDiagram P

attribute [local irreducible] MatrixModule.hom

theorem regular_pullback (O : CoordinateRing G) (L : SlotSystem J) (hf : Active f) :
    IsRegular (doubles O (L.slotsAt y)) (doubles O (L.slotsAt x)) (L.pull2 hf) :=
  have h : IsRegular (powers O (L.slotsAt y)) (powers O (L.slotsAt x)) (L.pullHom hf) :=
    IsRegular.pi fun i => IsRegular.eval _ (L.targetSlot hf i)
  (h.comp IsRegular.fst).pair (h.comp IsRegular.snd)

theorem regular_diagonal (O : CoordinateRing G) : IsRegular O (O.prod O) (groupDiagonal G) :=
  IsRegular.id.pair IsRegular.id

section
variable {U V C₁ C₂ : Cochain}

abbrev RealizesComponent (P : MatrixLabels L O)
    (i j : P.Label x) (β : RationalRep (doubles O (L.slotsAt x)) U)
    (p : MatrixEmbedding (P.idx j) (P.idx i) C₁ U) :=
  MatrixEmbedding.HasFullImage (P.matrixModule j).fst (P.matrixModule i).snd β p

theorem realizesComponent_reindexed {i j : P.Label x} {hf : Active f} {i' j' : P.Label y}
    (I : Mapped A hf i i') (J' : Mapped A hf j j')
    {β : RationalRep (doubles O (L.slotsAt y)) U}
    {p : MatrixEmbedding (P.idx j') (P.idx i') C₁ U}
    (h : RealizesComponent P i' j' β p) :
    MatrixEmbedding.HasFullImage ((P.matrixModule j).fst.restrictAlong _ (regular_pullback O L hf))
      ((P.matrixModule i).snd.restrictAlong _ (regular_pullback O L hf)) β
      (p.reindex (mapIndex J') (mapIndex I)) := by
  obtain rfl := mapped_label_eq I
  obtain rfl := mapped_label_eq J'
  exact h.reindex _ _ (fun g => P.m_active hf g.1) (fun g => P.m_active hf g.2)

theorem realizesComponent_tensor {i j : P.Label x} {c : Cuts p q}
    {i' j' : P.Label a} {i'' j'' : P.Label b}
    (I : SplitLabels A c i i' i'') (J' : SplitLabels A c j j' j'')
    {β : RationalRep (doubles O (L.slotsAt a)) U} {γ : RationalRep (doubles O (L.slotsAt b)) V}
    {r : MatrixEmbedding (P.idx j') (P.idx i') C₁ U}
    {s : MatrixEmbedding (P.idx j'') (P.idx i'') C₂ V}
    (h : RealizesComponent P i' j' β r) (k : RealizesComponent P i'' j'' γ s) :
    RealizesComponent P i j (U := U ⊗ V) (L.tensorAct c β γ)
      ((r.tensor s).reindex (splitIndex J') (splitIndex I)) := by
  obtain ⟨rfl, rfl⟩ := split_labels_eq I
  obtain ⟨rfl, rfl⟩ := split_labels_eq J'
  let e := (TensorProduct.congr h.matrixEquiv k.matrixEquiv).trans (P.tensorHomEquiv c β γ i j)
  have he (v : C₁ ⊗[ℂ] C₂) :
      ((r.tensor s).reindex (splitIndex J') (splitIndex I)).matrix v = (e v).val := by
    induction v with
    | add _ _ a b => simp [a,b]
    | tmul => ext; exact MatrixEmbedding.tensor_matrix _ _ _ _ ((splitIndex J') _) ((splitIndex I) _)
  exact ⟨fun t => he t ▸ (e t).2, fun {m} hm =>
    let ⟨t, ht⟩ := e.surjective ⟨m, hm⟩
    ⟨t, (he t).trans (congrArg Subtype.val ht)⟩⟩

end

namespace MatrixDiagram

variable (K P)

abbrev complex (d : Bool) (x : J) (i j : P.Label x) : Cochain :=
  MatrixEmbedding.equivariantComplex (P.matrixModule j).fst (P.matrixModule i).snd (K.obj x d)
    (K.equivariantComplex x d)

abbrev embeddingFamily (d : Bool) (x : J) :
    EmbeddingFamily (P.matrixModules x) (complex K P d x) (K.obj x d) :=
  fun i j => MatrixEmbedding.canonicalEmbedding (P.matrixModule j).fst (P.matrixModule i).snd
    (K.obj x d) (K.equivariantComplex x d)

theorem realizesComponent (d : Bool) (x : J) (i j : P.Label x) :
    RealizesComponent P i j (K.act x d) (embeddingFamily K P d x i j) :=
  MatrixEmbedding.hasFullImage (P.matrixModule j).fst (P.matrixModule i).snd (K.obj x d)
    (K.equivariantComplex x d)

theorem exists_actions (d : Bool) (x : J) :
    ∃ l r, ActionRealization (h := α.equivariantDGA x) l r (K.bimoduleActions x d)
      (embeddingFamily K P d x) (K.act x d) :=
  RealizesAction.exists_actions ⟨realizesComponent K P d x⟩ (K.bimoduleActions_act x d)

theorem exists_evaluation (x : J) (i j : P.Label x) :
    ∃ f, (embeddingFamily K P false x i j).Intertwines (coefficientEmbedding α P i j) f
      (K.eval x) :=
  (realizesComponent K P _ x i j).exists_intertwiner_of_equivariance _ (regular_diagonal _)
    (algebraEmbedding_hasFullImage (P.matrixModules x) (α.equivariantDGA x) i j) _
      (K.intertwinesAlong_eval x)

theorem exists_map (d : Bool) (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    ∃ g, (embeddingFamily K P d x i j).IntertwinesAlong (embeddingFamily K P d y i' j')
      g (K.map hf d) (mapIndex J') (mapIndex I) :=
  (realizesComponent K P d x i j).exists_intertwiner_of_equivariance _ (regular_pullback O L hf)
    (realizesComponent_reindexed I J' (realizesComponent K P d y i' j')) _ (K.act_map hf d)

theorem exists_split {d l r} (δ : OAI.CategoryTheory.BigradedDG.SquareZero.SplitsWeight d l r) (c : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A c i i' i'') (J' : SplitLabels A c j j' j'') :
    ∃ g, (embeddingFamily K P d x i j).IntertwinesAlong
      ((embeddingFamily K P l a i' j').tensor (embeddingFamily K P r b i'' j''))
      g (K.split c (toChargeSplit δ)) (splitIndex J') (splitIndex I) :=
  (realizesComponent K P d x i j).exists_intertwiner_of_actionMap
    (realizesComponent_tensor I J' (realizesComponent K P l a i' j')
        (realizesComponent K P r b i'' j''))
    _ (K.act_split c (toChargeSplit δ))

def diagram : ExtensionData A where
  component := complex K P
  left d x := (exists_actions K P d x).choose
  right d x := (exists_actions K P d x).choose_spec.choose
  map d _ _ _ hf _ _ _ _ i j := (exists_map K P d hf i j).choose
  split δ _ _ _ _ _ c _ _ _ _ _ _ i j := (exists_split K P δ c i j).choose
  augmentation x i j := (exists_evaluation K P x i j).choose

def realization : SystemRealization K (diagram K P) where
  matrixEmbedding := embeddingFamily K P
  actionRealization d x := (exists_actions K P d x).choose_spec.choose_spec
  face x i j := (exists_evaluation K P x i j).choose_spec
  map d _ _ _ hf _ _ _ _ i j := (exists_map K P d hf i j).choose_spec
  split δ _ _ _ _ _ c _ _ _ _ _ _ i j := (exists_split K P δ c i j).choose_spec

end MatrixDiagram
end MatrixKernel

open MatrixKernel

namespace KernelSystem

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.SquareZero hiding SplitsWeight

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {G : Type} [Group G] {O : CoordinateRing G} {L : SlotSystem J}
    {D : TensorCoefficients J} {α : D.Action L O} {K : KernelSystem α} {P : MatrixLabels L O}
    {x y z a b : J} {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

local notation "A" => α.matrixDiagram P

attribute [local irreducible] MatrixModule.hom

variable (K P)

def matrixSystem : Extension A where
  toExtensionData := MatrixDiagram.diagram K P
  laws := (MatrixDiagram.realization K P).diagramLaws

def matrixLaws : SystemRealization K (K.matrixSystem P).toExtensionData :=
  MatrixDiagram.realization K P

variable {d : Bool} {i j : P.Label x}

/-- Matrix of entries. -/
abbrev val (v : (K.matrixSystem P).component d x i j) :
    Matrix (P.idx j) (P.idx i) (K.obj x d) :=
  (show equivariantMatrices (P.matrixModules x) (K.act x d) i j from v).val

abbrev entryMap (t : P.idx i) (s : P.idx j) :
    (K.matrixSystem P).component d x i j ⟶ K.obj x d :=
  (MatrixDiagram.embeddingFamily K P d x i j).entry s t

theorem matrixSystem_left {k : P.Label x}
    (u : cell A j k) (v : (K.matrixSystem P).component d x i j) :
    K.val P (((K.matrixSystem P).left d x i j k).e u v) =
      Entry.pair (K.bimoduleActions x d).left (α.val P u) (K.val P v) :=
  ((K.matrixLaws P).actionRealization d x).left i j k u v

theorem matrixSystem_right {k : P.Label x}
    (u : (K.matrixSystem P).component d x j k) (v : cell A i j) :
    K.val P (((K.matrixSystem P).right d x i j k).e u v) =
      Entry.pair (K.bimoduleActions x d).right (K.val P u) (α.val P v) :=
  ((K.matrixLaws P).actionRealization d x).right i j k u v

theorem matrixSystem_eval (v : (K.matrixSystem P).component false x i j) :
    α.val P ((K.matrixSystem P).augmentation x i j v) =
      Entry.map (chainMap (K.eval x)) (K.val P v) :=
  ((K.matrixLaws P).face x i j).matrix_eq v

theorem matrixSystem_map (hf : Active f) (v : (K.matrixSystem P).component d x i j) (s : P.idx j)
    (t : P.idx i) :
    K.val P ((K.matrixSystem P).map d hf (maps_label α P hf i) (maps_label α P hf j) v)
      (P.col f s) (P.col f t) = chainMap (K.map hf d) (K.val P v s t) :=
  congrArg (fun l => chainMap l v)
    ((K.matrixLaws P).map d hf (maps_label α P hf i) (maps_label α P hf j) s t)

theorem matrixSystem_split {l r} (δ : OAI.CategoryTheory.BigradedDG.SquareZero.SplitsWeight d l r) (c : Cuts p q)
    (v : (K.matrixSystem P).component d x i j) (s : P.idx j) (t : P.idx i) :
    chainMap (K.entryMap P (P.col p t) (P.col p s) ⊗ₘ K.entryMap P (P.col q t) (P.col q s))
      ((K.matrixSystem P).split δ c (splits_label α P c i) (splits_label α P c j) v) =
        chainMap (K.split c (toChargeSplit δ)) (K.val P v s t) :=
  congrArg (fun m => chainMap m v)
    ((K.matrixLaws P).split δ c (splits_label α P c i) (splits_label α P c j) s t)

namespace Hom

variable {K P} {T : KernelSystem α}

def matrixSystem (h : K.Hom T) (P : MatrixLabels L O) : (K.matrixSystem P).Hom (T.matrixSystem P) :=
  (K.matrixLaws P).diagramMap (T.matrixLaws P) h

variable (P)

theorem operates_matrixSystem (h : K.Hom T) (d x i j) :
    ((K.matrixLaws P).matrixEmbedding d x i j).Intertwines
      ((T.matrixLaws P).matrixEmbedding d x i j)
      ((h.matrixSystem P).app d x i j) (h.app x d) :=
  (K.matrixLaws P).diagramMap_apply (T.matrixLaws P) h d x i j

theorem matrixSystem_app (h : K.Hom T) (v : (K.matrixSystem P).component d x i j) :
    T.val P ((h.matrixSystem P).app d x i j v) =
      Entry.map (chainMap (h.app x d)) (K.val P v) :=
  (h.operates_matrixSystem P d x i j).matrix_eq v

end Hom
end KernelSystem

end

end OAI.RepresentationTheory.Graded
