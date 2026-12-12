import OAI.CategoryTheory.BigradedDG.SquareZero.Extensions
import OAI.RepresentationTheory.Graded.ActionRealization

/-!
Reindexing matrix entries along label maps and splittings transports the structure maps of a
diagram. The entries detect its unit, composition and coassociativity laws.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.SquareZero

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {G : Type} [Group G] {O : CoordinateRing G} {L : SlotSystem J}
    {D : TensorCoefficients J} {α : D.Action L O} {P : MatrixLabels L O}
    {x y z a b : J} {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

local notation "A" => α.matrixDiagram P

attribute [local irreducible] MatrixModule.hom

theorem maps_label (α : D.Action L O) (P : MatrixLabels L O) (hf : Active f)
    (i : P.Label x) : Mapped (α.matrixDiagram P) hf i (P.tag f i) := rfl

theorem splits_label (α : D.Action L O) (P : MatrixLabels L O) (c : Cuts p q)
    (i : P.Label x) : SplitLabels (α.matrixDiagram P) c i (P.tag p i) (P.tag q i) := rfl

section
variable {hf : Active f} {c : Cuts p q} {i j : P.Label x}

theorem mapped_label_eq {i' : P.Label y} (I : Mapped A hf i i') :
    P.tag f i = i' := I

theorem split_labels_eq {i' : P.Label a} {i'' : P.Label b} (I : SplitLabels A c i i' i'') :
    P.tag p i = i' ∧ P.tag q i = i'' :=
  Prod.mk.inj I

def mapIndex {i' : P.Label y} (I : Mapped A hf i i') : P.idx i ≃ P.idx i' :=
  (P.shift hf i).trans (P.transportIndex (mapped_label_eq I))

def splitIndex {i' : P.Label a} {i'' : P.Label b} (I : SplitLabels A c i i' i'') :
    P.idx i ≃ P.idx i' × P.idx i'' :=
  (P.splitIndices c i).trans
    ((P.transportIndex (split_labels_eq I).1).prodCongr (P.transportIndex (split_labels_eq I).2))

def emptyIndex (P : MatrixLabels L O) (hx : IsEmpty (Slot x)) (i : P.Label x) : P.idx i ≃ Unit :=
  letI := (P.col_blank hx i).some
  Equiv.equivPUnit _

theorem mapIndex_eq {i' : P.Label y} (I : Mapped A hf i i') (s) :
    P.index (mapIndex I s) = P.indexMap f (P.index s) :=
  P.index_cast _ _

theorem fst_splitIndex {i' : P.Label a} {i'' : P.Label b}
    (I : SplitLabels A c i i' i'') (s) :
    P.index (splitIndex I s).1 = P.indexMap p (P.index s) :=
  P.index_cast _ _

theorem snd_splitIndex {i' : P.Label a} {i'' : P.Label b}
    (I : SplitLabels A c i i' i'') (s) :
    P.index (splitIndex I s).2 = P.indexMap q (P.index s) :=
  P.index_cast _ _

abbrev coefficientEmbedding (α : D.Action L O) (P : MatrixLabels L O) (i j : P.Label x) :
    MatrixEmbedding (P.idx j) (P.idx i) (cell (α.matrixDiagram P) i j) (underlyingChain (D.dg x)) :=
  algebraEmbedding (P.matrixModules x) (α.equivariantDGA x) i j

variable (α P) in
theorem coefficientEmbedding_respectsPairing (i j k : P.Label x) :
    (coefficientEmbedding α P j k).RespectsPairing (coefficientEmbedding α P i j)
      (coefficientEmbedding α P i k)
      (cell_pair A i j k) (LinearMap.mul ℂ (D.A x)) :=
  algebraEmbedding_product (P.matrixModules x) (α.equivariantDGA x) i j k

theorem coefficientEmbedding_map {i' j' : P.Label y}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    (coefficientEmbedding α P i j).IntertwinesAlong (coefficientEmbedding α P i' j')
      (cell_map A hf I J') (D.chainDiagram.map hf) (mapIndex J') (mapIndex I) := by
  obtain rfl := mapped_label_eq I
  obtain rfl := mapped_label_eq J'
  intro s t
  exact (α.witness_bridge P hf).square (x := i) (y := j)
    (i := P.index t) (j := P.index s) rfl rfl

theorem coefficientEmbedding_split {i' j' : P.Label a} {i'' j'' : P.Label b}
    (I : SplitLabels A c i i' i'') (J' : SplitLabels A c j j' j'') :
    (coefficientEmbedding α P i j).IntertwinesAlong ((coefficientEmbedding α P i' j').tensor
        (coefficientEmbedding α P i'' j''))
      (cell_split A c I J') (D.chainDiagram.split c) (splitIndex J') (splitIndex I) := by
  obtain ⟨rfl, rfl⟩ := split_labels_eq I
  obtain ⟨rfl, rfl⟩ := split_labels_eq J'
  intro s t
  exact (α.witness_fork P c).square (x := i) (y := j)
    (i := P.index t) (j := P.index s) rfl rfl

variable (α P) in
theorem coefficientEmbedding_unit (hx : IsEmpty (Slot x)) (i j : P.Label x) :
    (coefficientEmbedding α P i j).IntertwinesAlong (MatrixEmbedding.single (𝟙_ Cochain))
      (cell_unit A hx i j) (D.chainDiagram.unit hx).hom (emptyIndex P hx j) (emptyIndex P hx i) :=
  fun s t => (α.witness_unit P hx).square (x := i) (y := j)
    (i := P.index t) (j := P.index s) rfl rfl

end

/-- Raw `KernelSystem`, kernel part. -/
structure KernelFamily (α : D.Action L O) where
  obj (x : J) (d : Bool) : Cochain
  act (x : J) (d : Bool) : RationalRep (doubles O (L.slotsAt x)) (obj x d)
  equivariantComplex (x : J) (d : Bool) : EquivariantComplex (obj x d).cx (act x d)
  bimoduleActions (x : J) (d : Bool) : BimoduleActions (D.dg x) (obj x d).cx
  bimoduleActions_act (x : J) (d : Bool) (g) :
    (bimoduleActions x d).Tracks (bimoduleActions x d) (α.act x g.1) (α.act x g.2) (act x d g)

structure KernelDiagram (α : D.Action L O) extends KernelFamily α where
  map {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) : obj x d ⟶ obj y d
  act_map {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) :
    IntertwinesAlong (L.pull2 hf) (act x d) (act y d) (chainMap (map hf d))
  bimoduleActions_map {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) :
    (bimoduleActions x d).Tracks (bimoduleActions y d) (D.map hf) (D.map hf) (chainMap (map hf d))
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) {i j k} (w : ChargeSplit i j k) :
    obj x i ⟶ obj a j ⊗ obj b k
  act_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (g) (t) :
    chainMap (split c w) (act x i g t) =
      TensorProduct.map (act a j (L.part2 c.fst g)) (act b k (L.part2 c.snd g))
        (chainMap (split c w) t)
  left_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (v) (t) :
    chainMap (split c w) ((bimoduleActions x i).left v t) =
      tensorPair (D.dg b).toGrading (obj a j).cx.toGrading (bimoduleActions a j).left (bimoduleActions b k).left
        (D.split c v) (chainMap (split c w) t)
  right_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (t) (v) :
    chainMap (split c w) ((bimoduleActions x i).right t v) =
      tensorPair (obj b k).cx.toGrading (D.dg a).toGrading (bimoduleActions a j).right (bimoduleActions b k).right
        (chainMap (split c w) t) (D.split c v)
  eval (x : J) : obj x false ⟶ underlyingChain (D.dg x)
  along_eval (x : J) : IntertwinesAlong (groupDiagonal _) (act x false) (α.act x) (chainMap (eval x))
  left_eval (x : J) (v : D.A x) (t : obj x false) :
    chainMap (eval x) ((bimoduleActions x false).left v t) = v * (show D.A x from chainMap (eval x) t)
  right_eval (x : J) (t : obj x false) (v : D.A x) :
    chainMap (eval x) ((bimoduleActions x false).right t v) = (show D.A x from chainMap (eval x) t) * v

abbrev kernelDiagram (K : KernelSystem α) : KernelDiagram α :=
  { K with along_eval := K.intertwinesAlong_eval }

abbrev KernelDiagram.unit (K : KernelDiagram α) (hx : IsEmpty (Slot x)) :=
  K.eval x ≫ (D.chainDiagram.unit hx).hom

theorem toSquareZeroSplit {d l r : Bool} (δ : ChargeSplit d l r) : SplitsWeight d l r := by
  cases δ <;> rfl

theorem toChargeSplit {d l r : Bool} (δ : SplitsWeight d l r) : ChargeSplit d l r := by
  cases d <;> cases l <;> cases r <;> first | constructor | cases δ

structure FamilyRealization (K : KernelFamily α) (s : ExtensionData A) where
  matrixEmbedding (d : Bool) (x : J) :
    EmbeddingFamily (P.matrixModules x) (s.component d x) (K.obj x d)
  actionRealization (d : Bool) (x : J) :
    ActionRealization (h := α.equivariantDGA x) (s.left d x) (s.right d x)
      (K.bimoduleActions x d) (matrixEmbedding d x) (K.act x d)

/-- Coefficient realization (even without unary laws). -/
structure DiagramRealization (K : KernelDiagram α) (s : ExtensionData A)
    extends FamilyRealization K.toKernelFamily s where
  face (x : J) (i j) :
    (matrixEmbedding false x i j).Intertwines (coefficientEmbedding α P i j)
      (s.augmentation x i j) (K.eval x)
  map (d) {x y : J} {f : x ⟶ y} (hf : Active f) {i j i' j'}
      (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    (matrixEmbedding d x i j).IntertwinesAlong (matrixEmbedding d y i' j')
      (s.map d hf I J') (K.map hf d) (mapIndex J') (mapIndex I)
  split {d l r} (δ : SplitsWeight d l r)
      {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j i' j' i'' j''}
      (I : SplitLabels A c i i' i'') (J' : SplitLabels A c j j' j'') :
    (matrixEmbedding d x i j).IntertwinesAlong ((matrixEmbedding l a i' j').tensor (matrixEmbedding r b i'' j''))
      (s.split δ c I J') (K.split c (toChargeSplit δ)) (splitIndex J') (splitIndex I)

abbrev SystemRealization (K : KernelSystem α) (s : ExtensionData A) :=
  DiagramRealization (kernelDiagram K) s

structure CompleteLabels (P : MatrixLabels L O) where
  reductive (x : J) : Reductive (powers O (L.slotsAt x))
  spansCoordinates (x : J) : SpansCoordinates (P.matrixModules x)

end MatrixKernel

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.SquareZero

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {G : Type} [Group G] {O : CoordinateRing G} {L : SlotSystem J}
    {D : TensorCoefficients J} {α : D.Action L O} {P : MatrixLabels L O}
    {x y z a b : J} {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

local notation "A" => α.matrixDiagram P

attribute [local irreducible] MatrixModule.hom

abbrev Reflects {L M : Type} {C U V : Cochain} (p : MatrixEmbedding L M C U)
    (g h : U ⟶ V) (law : Prop) :=
  (g = h → law) ∧
    (law → ∀ t, Entry.map (chainMap g) (p.matrix t) = Entry.map (chainMap h) (p.matrix t))

namespace DiagramRealization
variable {K : KernelDiagram α} {s : ExtensionData (α.matrixDiagram P)} (B : DiagramRealization K s)

theorem reflects_face_map {x y : J} {f : x ⟶ y} (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    Reflects (B.matrixEmbedding false x i j)
      (K.eval x ≫ D.chainDiagram.map hf)
      (K.map hf false ≫ K.eval y)
      (s.augmentation x i j ≫ cell_map A hf I J' =
        s.map false hf I J' ≫ s.augmentation y i' j') :=
  ((B.face x i j).intertwinesAlong.comp (coefficientEmbedding_map I J')).determines_maps
    ((B.map false hf I J').comp (B.face y i' j').intertwinesAlong) rfl rfl

theorem reflects_face_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    Reflects (B.matrixEmbedding false x i j)
      (K.eval x ≫ D.chainDiagram.split d)
      (K.split d .unmarked ≫ (K.eval a ⊗ₘ K.eval b))
      (s.augmentation x i j ≫ cell_split A d I J' =
        s.split .nil d I J' ≫ (s.augmentation a i' j' ⊗ₘ s.augmentation b i'' j'')) :=
  ((B.face x i j).intertwinesAlong.comp (coefficientEmbedding_split I J')).determines_maps
    ((B.split .nil d I J').comp
      ((B.face a i' j').intertwinesAlong.tensor (B.face b i'' j'').intertwinesAlong)) rfl rfl

theorem reflects_map_id (w : Bool) (x : J) (i j) :
    Reflects (B.matrixEmbedding w x i j)
      (K.map (Active.id x) w)
      (𝟙 _)
      (s.map w (Active.id x) (.id A i) (.id A j) = 𝟙 (s.component w x i j)) := by
  refine (B.map w _ (.id A i) (.id A j)).determines_maps (.id _) ?_ ?_
  all_goals ext; apply P.index_injective; rw [mapIndex_eq, P.index_id]; rfl

theorem reflects_map_comp (w : Bool) {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
    (hf : Active f) (hg : Active g)
    {i j i' j' i'' j''} (I : Mapped A hf i i') (J' : Mapped A hf j j')
    (Ka : Mapped A hg i' i'') (L : Mapped A hg j' j'') :
    Reflects (B.matrixEmbedding w x i j)
      (K.map (hf.comp hg) w)
      (K.map hf w ≫ K.map hg w)
      (s.map w (hf.comp hg) (I.comp Ka) (J'.comp L) = s.map w hf I J' ≫ s.map w hg Ka L) := by
  refine (B.map w (hf.comp hg) (I.comp Ka) (J'.comp L)).determines_maps
    ((B.map w hf I J').comp (B.map w hg Ka L)) ?_ ?_
  all_goals ext; apply P.index_injective; simp only [Equiv.trans_apply, mapIndex_eq, P.index_comp]

theorem reflects_flip {w wa wb} (δ : SplitsWeight w wa wb)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    Reflects (B.matrixEmbedding w x i j)
      (K.split d.flip (toChargeSplit δ.flip))
      (K.split d (toChargeSplit δ) ≫ (β_ _ _).hom)
      (s.split δ.flip d.flip I.flip J'.flip = s.split δ d I J' ≫ (β_ _ _).hom) := by
  refine (B.split δ.flip d.flip I.flip J'.flip).determines_maps
    ((B.split δ d I J').comp (MatrixEmbedding.swap _ _)) ?_ ?_
  all_goals
    ext
    <;> apply P.index_injective
    <;> simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      fst_splitIndex, snd_splitIndex]

theorem reflects_unit (w : Bool) {x e : J} {p : x ⟶ e} {q : x ⟶ x} (d : Cuts p q) (eq : q = 𝟙 x)
    (he : IsEmpty (Slot e)) {i j i' j'}
    (I : SplitLabels A d i i' i) (J' : SplitLabels A d j j' j) :
    Reflects (B.matrixEmbedding w x i j)
      (K.split d (.nil w) ≫ K.unit he ▷ K.obj x w)
      ((λ_ _).inv)
      (s.split (.r w) d I J' ≫ (s.augmentation _ _ _ ≫ cell_unit A he i' j') ▷ s.component w x i j =
          (λ_ _).inv) := by
  refine ((B.split (.r w) d I J').comp
    (((B.face _ i' j').intertwinesAlong.comp (coefficientEmbedding_unit α P he i' j')).tensor (.id _))).determines_maps
    (MatrixEmbedding.leftUnitorInv _) ?_ ?_
  all_goals
    refine Equiv.ext fun t => Prod.ext (Subsingleton.elim ..) (P.index_injective _ ?_)
  · exact (snd_splitIndex J' t).trans (by rw [eq, P.index_id]; rfl)
  · exact (snd_splitIndex I t).trans (by rw [eq, P.index_id]; rfl)

theorem reflects_natural {w wa wb} (δ : SplitsWeight w wa wb)
    {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
    (cx : Cuts p q) (cy : Cuts p' q')
    (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r)
    {i j k l' m n i' j' k' l'' m' n'}
    (I : SplitLabels A cx i k m) (J' : SplitLabels A cx j l' n)
    (Ka : SplitLabels A cy i' k' m') (L : SplitLabels A cy j' l'' n')
    (Pa : Mapped A hf i i') (Q : Mapped A hf j j')
    (U : Mapped A hl k k') (V : Mapped A hl l' l'')
    (W : Mapped A hr m m') (Z : Mapped A hr n n') :
    Reflects (B.matrixEmbedding w x i j)
      (K.map hf w ≫ K.split cy (toChargeSplit δ))
      (K.split cx (toChargeSplit δ) ≫ (K.map hl wa ⊗ₘ K.map hr wb))
      (s.map w hf Pa Q ≫ s.split δ cy Ka L =
        s.split δ cx I J' ≫ (s.map wa hl U V ⊗ₘ s.map wb hr W Z)) := by
  refine ((B.map w hf Pa Q).comp (B.split δ cy Ka L)).determines_maps
    ((B.split δ cx I J').comp ((B.map wa hl U V).tensor (B.map wb hr W Z))) ?_ ?_
  all_goals
    ext <;> apply P.index_injective
    all_goals
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
        mapIndex_eq, fst_splitIndex, snd_splitIndex, ← P.index_comp, el, er]

theorem reflects_coassoc {w wa wb wc w₁ w₂} (dd₀ : SplitsWeight w₁ wa wb)
    (de₀ : SplitsWeight w₂ wb wc)
    (df₀ : SplitsWeight w w₁ wc) (dg₀ : SplitsWeight w wa w₂)
    {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {t : bc ⟶ c}
    {l : x ⟶ a} {h : x ⟶ c}
    (d : Cuts p q) (e : Cuts r t) (f : Cuts i h) (g : Cuts l j)
    (e₁ : i ≫ p = l) (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ t = h)
    {X Y U V j₁ β γ δ η κ S T}
    (df : SplitLabels A f X U η) (df' : SplitLabels A f Y V κ)
    (dd : SplitLabels A d U j₁ γ) (dd' : SplitLabels A d V β δ)
    (dg : SplitLabels A g X j₁ S) (dg' : SplitLabels A g Y β T)
    (de : SplitLabels A e S γ η) (de' : SplitLabels A e T δ κ) :
    Reflects (B.matrixEmbedding w x X Y)
      (K.split f (toChargeSplit df₀) ≫ K.split d (toChargeSplit dd₀) ▷ K.obj c wc ≫ (α_ _ _ _).hom)
      (K.split g (toChargeSplit dg₀) ≫ K.obj a wa ◁ K.split e (toChargeSplit de₀))
      (s.split df₀ f df df' ≫ s.split dd₀ d dd dd' ▷ s.component wc c η κ ≫
        (α_ _ _ _).hom =
        s.split dg₀ g dg dg' ≫ s.component wa a j₁ β ◁ s.split de₀ e de de') := by
  refine ((B.split df₀ f df df').comp
    (((B.split dd₀ d dd dd').tensor (.id _)).comp (MatrixEmbedding.assoc _ _ _))).determines_maps
    ((B.split dg₀ g dg dg').comp
      ((MatrixEmbedding.IntertwinesAlong.id _).tensor (B.split de₀ e de de'))) ?_ ?_
  all_goals
    ext <;> apply P.index_injective
    all_goals
      simp only [Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
        Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
        fst_splitIndex, snd_splitIndex, ← P.index_comp, e₁, e₂, e₃]

theorem intertwines_id {C U : Cochain} {L M : Type} (p : MatrixEmbedding L M C U) :
    p.Intertwines p (𝟙 _) (𝟙 _) := fun _ _ => rfl

include B

theorem face_left (x i j k u v) :
    s.augmentation x i k ((s.left false x i j k).e u v) =
      (cell_pair A i j k).e u (s.augmentation x i j v) :=
  ((B.actionRealization false x).left i j k).square (coefficientEmbedding_respectsPairing α P i j k)
    (intertwines_id _) (B.face x i j) (B.face x i k)
    (K.left_eval x) u v

theorem face_right (x i j k u v) :
    s.augmentation x i k ((s.right false x i j k).e u v) =
      (cell_pair A i j k).e (s.augmentation x j k u) v :=
  ((B.actionRealization false x).right i j k).square (coefficientEmbedding_respectsPairing α P i j
      k)
    (B.face x j k) (intertwines_id _) (B.face x i k)
    (K.right_eval x) u v

theorem map_left (w : Bool) {x y : J} {f : x ⟶ y} (hf : Active f) {i j k i' j' k'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') (Ka : Mapped A hf k k') (u v) :
    s.map w hf I Ka ((s.left w x i j k).e u v) =
      (s.left w y i' j' k').e (cell_map A hf J' Ka u) (s.map w hf I J' v) :=
  ((B.actionRealization w x).left i j k).square
    (((B.actionRealization w y).left i' j' k').reindex (mapIndex Ka) (mapIndex J') (mapIndex I))
    (coefficientEmbedding_map J' Ka).intertwines (B.map w hf I J').intertwines
      (B.map w hf I Ka).intertwines
    (K.bimoduleActions_map hf w).left u v

theorem map_right (w : Bool) {x y : J} {f : x ⟶ y} (hf : Active f) {i j k i' j' k'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') (Ka : Mapped A hf k k') (u v) :
    s.map w hf I Ka ((s.right w x i j k).e u v) =
      (s.right w y i' j' k').e (s.map w hf J' Ka u) (cell_map A hf I J' v) :=
  ((B.actionRealization w x).right i j k).square
    (((B.actionRealization w y).right i' j' k').reindex (mapIndex Ka) (mapIndex J') (mapIndex I))
    (B.map w hf J' Ka).intertwines (coefficientEmbedding_map I J').intertwines
      (B.map w hf I Ka).intertwines
    (K.bimoduleActions_map hf w).right u v

set_option maxRecDepth 1536

theorem split_left {w wa wb} (δ : SplitsWeight w wa wb)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j k i' j' k' i'' j'' k''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') (Ka : SplitLabels A d k k' k'')
      (u v) :
    s.split δ d I Ka ((s.left w x i j k).e u v) =
      (Tensor.pair (s.left wa a i' j' k') (s.left wb b i'' j'' k'')).e
        (cell_split A d J' Ka u) (s.split δ d I J' v) :=
  ((B.actionRealization w x).left i j k).square
    ((((B.actionRealization wa a).left i' j' k').tensor
      ((B.actionRealization wb b).left i'' j'' k'')).reindex (splitIndex Ka) (splitIndex J') (splitIndex I))
    (coefficientEmbedding_split J' Ka).intertwines (B.split δ d I J').intertwines
      (B.split δ d I Ka).intertwines
    (K.left_split d (toChargeSplit δ)) u v

theorem split_right {w wa wb} (δ : SplitsWeight w wa wb)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j k i' j' k' i'' j'' k''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') (Ka : SplitLabels A d k k' k'')
      (u v) :
    s.split δ d I Ka ((s.right w x i j k).e u v) =
      (Tensor.pair (s.right wa a i' j' k') (s.right wb b i'' j'' k'')).e
        (s.split δ d J' Ka u) (cell_split A d I J' v) :=
  ((B.actionRealization w x).right i j k).square
    ((((B.actionRealization wa a).right i' j' k').tensor
      ((B.actionRealization wb b).right i'' j'' k'')).reindex (splitIndex Ka) (splitIndex J') (splitIndex I))
    (B.split δ d J' Ka).intertwines (coefficientEmbedding_split I J').intertwines
      (B.split δ d I Ka).intertwines
    (K.right_split d (toChargeSplit δ)) u v

end DiagramRealization

theorem SystemRealization.diagramLaws {K : KernelSystem α} {s : ExtensionData A}
    (B : SystemRealization K s) :
    Laws s where
  left_one w x := (B.actionRealization w x).bimoduleLaws.left_one
  right_one w x := (B.actionRealization w x).bimoduleLaws.right_one
  left_left w x := (B.actionRealization w x).bimoduleLaws.left_left
  left_right w x := (B.actionRealization w x).bimoduleLaws.left_right
  right_right w x := (B.actionRealization w x).bimoduleLaws.right_right
  map_left := B.map_left
  map_right := B.map_right
  split_left := B.split_left
  split_right := B.split_right
  augmentation_left := B.face_left
  augmentation_right := B.face_right
  ideal_zero_empty {x} h i j _ :=
    (B.matrixEmbedding true x i j).ext_entry (fun _ _ => (K.split_empty h).allEq _ _)
  augmentation_map hf _ _ _ _ I J' := (B.reflects_face_map hf I J').1 (K.natural_eval hf).symm
  augmentation_split d _ _ _ _ _ _ I J' := (B.reflects_face_split d I J').1 (K.split_eval d)
  map_id w x i j := (B.reflects_map_id w x i j).1 (K.map_id x w)
  map_comp w _ _ _ _ _ hf hg _ _ _ _ _ _ I J' k l :=
    (B.reflects_map_comp w hf hg I J' k l).1 (K.map_comp hf hg w)
  flip δ _ _ _ _ _ d _ _ _ _ _ _ I J' := (B.reflects_flip δ d I J').1 (K.flip d (toChargeSplit δ))
  cons w _ _ _ _ d eq he _ _ _ _ I J' := (B.reflects_unit w d eq he I J').1 (by
    simpa only [← K.unit_eval he] using (K.cons d eq he w))
  natural δ _ _ _ _ _ _ _ _ _ _ _ _ _ d e hf hl hr el er _ _ _ _ _ _ _ _ _ _ _ _ i j k l p q u v w z :=
    (B.reflects_natural δ d e hf hl hr el er i j k l p q u v w z).1
      (K.natural d e hf hl hr el er (toChargeSplit δ))
  coassoc D E F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ d e f g x y z _ _ _ _ _ _ _ _ _ _ _ _ i j k l m n o p :=
    (B.reflects_coassoc D E F G d e f g x y z i j k l m n o p).1
      (K.coassoc d e f g x y z (toChargeSplit D) (toChargeSplit E) (toChargeSplit F) (toChargeSplit G))

namespace DiagramRealization

variable {K : KernelDiagram α} {s : ExtensionData (α.matrixDiagram P)} (B : DiagramRealization K s)
  (ds : CompleteLabels P)

include ds in
theorem ext_entries {U : Cochain} {w : Bool} {g h : K.obj x w ⟶ U}
    (e : ∀ i j v, Entry.map (chainMap g) ((B.matrixEmbedding w x i j).matrix v) =
      Entry.map (chainMap h) ((B.matrixEmbedding w x i j).matrix v)) : g = h :=
  (B.actionRealization w x).ext_on_entries (ds.reductive x) (ds.spansCoordinates x) e

include B ds in
theorem subsingleton_empty (h : Laws s) (hx : IsEmpty (Slot x)) :
    Subsingleton (K.obj x true) := by
  have e : (LinearMap.id : K.obj x true →ₗ[ℂ] K.obj x true) = 0 :=
    ((B.actionRealization true x).spansMatrices.entriesGenerate (ds.reductive x) (ds.spansCoordinates x)).ext (by
      rintro i j _ ⟨v, rfl⟩
      rw [h.ideal_zero_empty hx i j v]
      simp)
  exact ⟨fun a b => (LinearMap.congr_fun e a).trans (LinearMap.congr_fun e b).symm⟩

variable (h : Laws s)

private theorem cut_eq {i : P.Label x} {l : P.Label a} {r : P.Label b}
    (c : Cuts p q) (e : P.tag p i = l) (f : P.tag q i = r) :
    SplitLabels A c i l r := by
  subst l r
  exact splits_label ..

include B ds h

theorem natural {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
      {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
      (cx : Cuts p q) (cy : Cuts p' q')
      (hf : Active f) (hl : Active l) (hr : Active r)
      (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r)
      {i j k} (w : ChargeSplit i j k) :
    K.map hf i ≫ K.split cy w = K.split cx w ≫ (K.map hl j ⊗ₘ K.map hr k) := by
  apply B.ext_entries ds
  intro X Y
  have hy (X : P.Label x) :
      SplitLabels A cy (P.tag f X) (P.tag l (P.tag p X)) (P.tag r (P.tag q X)) :=
    cut_eq _ (by rw [← P.tag_comp, el, P.tag_comp]) (by rw [← P.tag_comp, er, P.tag_comp])
  exact (B.reflects_natural (toSquareZeroSplit w) cx cy hf hl hr el er
    (splits_label _ _ _ X) (splits_label _ _ _ Y) (hy X) (hy Y)
    (maps_label ..) (maps_label ..)
    (maps_label ..) (maps_label ..)
    (maps_label ..) (maps_label ..)).2 (h.natural _ _ _ _ _ _ el er _ _ _ _ _ _ _ _ _ _)

theorem coassoc {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {t : bc ⟶ c}
      {l : x ⟶ a} {r₀ : x ⟶ c} (d : Cuts p q) (e : Cuts r t)
      (f : Cuts i r₀) (g : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ t = r₀)
      {o a₀ b₀ c₀ ab₀ bc₀}
      (wd : ChargeSplit ab₀ a₀ b₀) (we : ChargeSplit bc₀ b₀ c₀)
      (wf : ChargeSplit o ab₀ c₀) (wg : ChargeSplit o a₀ bc₀) :
    K.split f wf ≫ K.split d wd ▷ K.obj c c₀ ≫ (α_ _ _ _).hom =
      K.split g wg ≫ K.obj a a₀ ◁ K.split e we := by
  apply B.ext_entries ds
  intro X Y
  have hg (X : P.Label x) : SplitLabels A g X (P.tag p (P.tag i X)) (P.tag j X) :=
    cut_eq _ (by rw [← e₁, P.tag_comp]) rfl
  have he (X : P.Label x) :
      SplitLabels A e (P.tag j X) (P.tag q (P.tag i X)) (P.tag r₀ X) :=
    cut_eq _ (by rw [← P.tag_comp, ← P.tag_comp, e₂]) (by rw [← P.tag_comp, e₃])
  exact (B.reflects_coassoc (toSquareZeroSplit wd) (toSquareZeroSplit we) (toSquareZeroSplit wf)
      (toSquareZeroSplit wg) d e f g e₁ e₂ e₃
    (splits_label _ _ _ X) (splits_label _ _ _ Y)
    (splits_label ..) (splits_label ..)
    (hg X) (hg Y) (he X) (he Y)).2
    (h.coassoc _ _ _ _ d e f g e₁ e₂ e₃ _ _ _ _ _ _ _ _)

theorem leftUnit {x e : J} {p : x ⟶ e} {q : x ⟶ x} (c : Cuts p q)
      (eq : q = 𝟙 x) (he : IsEmpty (Slot e)) (d : Bool) :
    K.split c (.nil d) ≫ K.unit he ▷ K.obj x d = (λ_ _).inv := by
  apply B.ext_entries ds
  intro X Y
  have nil (X : P.Label x) : SplitLabels A c X (P.tag p X) X :=
    cut_eq _ rfl (by rw [eq, P.tag_id])
  exact (B.reflects_unit d c eq he (nil X) (nil Y)).2 (h.cons d c eq he _ _)

def kernelSystem (B : DiagramRealization K s) (ds : CompleteLabels P) (h : Laws s) :
    KernelSystem α :=
  { K with
    intertwinesAlong_eval := K.along_eval
    unit := K.unit
    unit_eval _ := rfl
    map_id _ d := B.ext_entries ds fun i j =>
      (B.reflects_map_id d _ i j).2 (h.map_id ..)
    map_comp hf hg d := B.ext_entries ds fun i j =>
      (B.reflects_map_comp d hf hg (maps_label _ _ _ i) (maps_label _ _ _ j)
        (maps_label ..) (maps_label ..)).2 (h.map_comp ..)
    flip c _ _ _ w := B.ext_entries ds fun i j =>
      (B.reflects_flip (toSquareZeroSplit w) c (splits_label _ _ _ i) (splits_label _ _ _ j)).2
        (h.flip ..)
    cons := B.leftUnit ds h
    natural := B.natural ds h
    coassoc := B.coassoc ds h
    split_empty := B.subsingleton_empty ds h
    natural_eval hf := Eq.symm (B.ext_entries ds fun i j =>
      (B.reflects_face_map hf (maps_label _ _ _ i) (maps_label _ _ _ j)).2 (h.augmentation_map ..))
    split_eval d := B.ext_entries ds fun i j =>
      (B.reflects_face_split d (splits_label _ _ _ i) (splits_label _ _ _ j)).2 (h.augmentation_split ..) }

end DiagramRealization

namespace SystemRealization

variable {K T : KernelSystem α} {s t : ExtensionData (α.matrixDiagram P)}
    (B : SystemRealization K s) (C : SystemRealization T t) (h : K.Hom T)

theorem exists_diagramMap :
    ∃ g : ExtensionMap s t, ∀ d x i j, (B.matrixEmbedding d x i j).Intertwines
      (C.matrixEmbedding d x i j)
      (g.app d x i j) (h.app x d) := by
  choose f e using fun d x i j =>
    ((B.actionRealization d x).hasFullImage i j).exists_intertwiner_of_actionMap ((C.actionRealization d x).hasFullImage i j)
      (h.app x d) (h.equi x d)
  exact ⟨{
    app := f
    left d x i j k := ((B.actionRealization d x).left i j k).square
      ((C.actionRealization d x).left i j k) (DiagramRealization.intertwines_id _) (e _ _ _ _) (e _ _ _ _)
      (h.bimoduleActions x d).left
    right d x i j k := ((B.actionRealization d x).right i j k).square
      ((C.actionRealization d x).right i j k) (e _ _ _ _) (DiagramRealization.intertwines_id _) (e _ _ _ _)
      (h.bimoduleActions x d).right
    augmentation x i j := ((((e _ _ _ _).intertwinesAlong.comp (C.face x i j).intertwinesAlong).determines_maps
      (B.face x i j).intertwinesAlong rfl rfl).1 (h.eval x))
    map d _ _ _ hf _ _ _ _ I J' :=
      (((e _ _ _ _).intertwinesAlong.comp (C.map d hf I J')).determines_maps
        ((B.map d hf I J').comp (e _ _ _ _).intertwinesAlong) rfl rfl).1 (h.natural hf d).symm
    split δ _ _ _ _ _ c _ _ _ _ _ _ I J' :=
      (((e _ _ _ _).intertwinesAlong.comp (C.split δ c I J')).determines_maps
        ((B.split δ c I J').comp ((e _ _ _ _).intertwinesAlong.tensor (e _ _ _ _).intertwinesAlong)) rfl rfl).1
        (h.split c _) }, e⟩

/-- Transfer an arrow. -/
def diagramMap : ExtensionMap s t := (exists_diagramMap B C h).choose

theorem diagramMap_apply (d x i j) :
    (B.matrixEmbedding d x i j).Intertwines (C.matrixEmbedding d x i j)
      ((diagramMap B C h).app d x i j) (h.app x d) :=
  (exists_diagramMap B C h).choose_spec d x i j

/-- Identity arrow on `KernelSystem`. -/
def idHom (K : KernelSystem α) : K.Hom K where
  app _ _ := 𝟙 _
  natural _ _ := rfl
  unit _ := rfl
  split := by intros; simp
  equi _ _ _ _ := rfl
  bimoduleActions _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  eval _ := rfl

include B in
theorem iso (C : SystemRealization K t) :
    ∃ g : ExtensionMap s t, ∀ d x i j, Function.Bijective (g.app d x i j) := by
  refine ⟨diagramMap B C (idHom K), fun d x i j => ?_⟩
  have e (v) : (C.matrixEmbedding d x i j).matrix ((diagramMap B C (idHom K)).app d x i j v) =
      (B.matrixEmbedding d x i j).matrix v :=
    (diagramMap_apply B C (idHom K) d x i j).matrix_eq v
  constructor
  · intro u v h
    apply (B.matrixEmbedding d x i j).injective
    rw [← e, ← e, h]
  · intro v
    obtain ⟨u, hu⟩ :=
      ((B.actionRealization d x).hasFullImage i j).onto
        (((C.actionRealization d x).hasFullImage i j).mem v)
    exact ⟨u, (C.matrixEmbedding d x i j).injective ((e u).trans hu)⟩

end SystemRealization

end MatrixKernel

end

end OAI.RepresentationTheory.Graded
