module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Rowwise
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Homological Quillen theorem A

If for every object of D, the category of arrows from F into that
object has acyclic nerve for coefficients A (i.e. augmentation is a
quasi-isomorphism), then F induces a homology isomorphism. Also the
dual version.
-/

noncomputable section
open CategoryTheory Simplicial Opposite

namespace OAI.NumberTheory.Transcendence.SC
universe u

variable (A : Type*) [AddCommGroup A]
  {C D T : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory T]

namespace Bridge

variable (F : C ⥤ T) (G : D ⥤ T)
  {p q p' q' : ℕ}

structure Box (p q : ℕ) where
  src : Fin (p+1) ⥤ C
  tgt : Fin (q+1) ⥤ D
  edge (i j) : F.obj (src.obj i) ⟶ G.obj (tgt.obj j)
  pre {i i'} (f : i ⟶ i') (j) : F.map (src.map f) ≫ edge i' j = edge i j
  post {j j'} (i) (g : j ⟶ j') : edge i j ≫ G.map (tgt.map g) = edge i j'

def pull (α : ⦋p'⦌ ⟶ ⦋p⦌) (β : ⦋q'⦌ ⟶ ⦋q⦌)
    (b : Box F G p q) : Box F G p' q' where
  src := α.toOrderHom.monotone.functor ⋙ b.src
  tgt := β.toOrderHom.monotone.functor ⋙ b.tgt
  edge _ _ := b.edge _ _
  pre _ _ := b.pre _ _
  post _ _ := b.post _ _


def bridge : Bi (Type u) where
  obj z := Box F G z.1.unop.len z.2.unop.len
  map f := ↾pull F G f.1.unop f.2.unop
  map_id _ := rfl
  map_comp _ _ := rfl

open Bi (left diagTo)

def source : bridge F G ⟶ left (nerve C) where
  app _ := ↾Box.src
  naturality _ _ _ := rfl

def target : (bridge F G).swap ⟶ left (nerve D) where
  app _ := ↾Box.tgt
  naturality _ _ _ := rfl

def sourceD : (bridge F G).diag ⟶ nerve C := diagTo (source F G)
def targetD : (bridge F G).diag ⟶ nerve D := diagTo (Z := (bridge F G).swap) (target F G)

lemma Box.mk_edge {src tgt} {e e'} {pr po pr' po'}
    (h : ∀ i j, e i j = e' i j) :
    (Box.mk src tgt e pr po : Box F G p q) = Box.mk src tgt e' pr' po' := by
  obtain rfl : e=e' := funext fun _ => funext (h _)
  rfl

abbrev diagA (x : nerve C _⦋p⦌) :=
  StructuredArrow (F.obj (x.obj (Fin.last p))) G

def readA (b : Box F G p q) : nerve (diagA F G b.src) _⦋q⦌ :=
  b.tgt.toStructuredArrow _ G (b.edge _) (fun g => b.post _ g)

def packA (x : nerve C _⦋p⦌) (y : nerve (diagA F G x) _⦋q⦌) : Box F G p q where
  src := x
  tgt := y ⋙ StructuredArrow.proj _ _
  edge i j := F.map (x.map (homOfLE (Fin.le_last i))) ≫ (y.obj j).hom
  pre f j := by rw [← Category.assoc, ← F.map_comp, ← x.map_comp]; rfl
  post i g := by rw [Category.assoc]; exact congrArg (_ ≫ ·) (StructuredArrow.w (y.map g))

lemma pack_readA (b : Box F G p q) : packA F G b.src (readA F G b) = b :=
  Box.mk_edge F G (fun _ _ => b.pre _ _)

set_option backward.isDefEq.respectTransparency false in
lemma read_packA (x : nerve C _⦋p⦌) (y : nerve (diagA F G x) _⦋q⦌) :
    readA F G (packA F G x y) = y := by
  unfold readA packA
  dsimp
  simp
  rfl

def includeA (x : nerve C _⦋p⦌) :
    nerve (diagA F G x) ⟶ (bridge F G).row p where
  app _ := ↾packA F G x
  naturality _ _ _ := rfl

lemma source_qiso
    (h : ∀ t : T, (aug A (nerve (StructuredArrow t G))).Qiso) :
    (chainMap A (sourceD F G)).Qiso := by
  refine Bi.diag_chain_qiso A (source F G) fun p =>
    Bi.rowTo_qiso A (source F G) p (fun x => includeA F G x) ?_ (fun _ _ _ => rfl) (fun _ => h _)
  intro n
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => ⟨Box.src b, readA F G b⟩, ?_, fun b => pack_readA F G b⟩
  rintro ⟨x,y⟩
  exact congrArg (Sigma.mk x) (read_packA F G x y)

abbrev diagB (y : nerve D _⦋q⦌) :=
  CostructuredArrow F (G.obj (y.obj 0))

def readB (b : Box F G p q) : nerve (diagB F G b.tgt) _⦋p⦌ :=
  b.src.toCostructuredArrow F _ (fun i => b.edge i _) (fun f => b.pre f _)

def packB (y : nerve D _⦋q⦌) (x : nerve (diagB F G y) _⦋p⦌) : Box F G p q where
  src := x ⋙ CostructuredArrow.proj _ _
  tgt := y
  edge i j := (x.obj i).hom ≫ G.map (y.map (homOfLE (Fin.zero_le j)))
  pre f j := by rw [← Category.assoc]; exact congrArg (· ≫ _) (CostructuredArrow.w (x.map f))
  post i g := by rw [Category.assoc, ← G.map_comp, ← y.map_comp]; rfl

lemma pack_readB (b : Box F G p q) : packB F G b.tgt (readB F G b) = b :=
  Box.mk_edge F G (fun _ _ => b.post _ _)

set_option backward.isDefEq.respectTransparency false in
lemma read_packB (y : nerve D _⦋q⦌) (x : nerve (diagB F G y) _⦋p⦌) :
    readB F G (packB F G y x) = x := by
  unfold readB packB
  dsimp
  simp
  rfl

def includeB (y : nerve D _⦋q⦌) :
    nerve (diagB F G y) ⟶ (bridge F G).swap.row q where
  app _ := ↾packB F G y
  naturality _ _ _ := rfl

lemma target_qiso
    (h : ∀ t : T, (aug A (nerve (CostructuredArrow F t))).Qiso) :
    (chainMap A (targetD F G)).Qiso := by
  refine Bi.diag_chain_qiso A (target F G) fun q =>
    Bi.rowTo_qiso A (target F G) q (fun y => includeB F G y) ?_ (fun _ _ _ => rfl) (fun _ => h _)
  intro n
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => ⟨Box.tgt b, readB F G b⟩, ?_, fun b => pack_readB F G b⟩
  rintro ⟨y,x⟩
  exact congrArg (Sigma.mk y) (read_packB F G y x)

def compareBox (b : Box F G p q) : Box (𝟭 T) (𝟭 T) p q where
  src := b.src ⋙ F
  tgt := b.tgt ⋙ G
  edge := b.edge
  pre := b.pre
  post := b.post

def compare : (bridge F G).diag ⟶ (bridge (𝟭 T) (𝟭 T)).diag where
  app _ := ↾compareBox F G
  naturality _ _ _ := rfl

lemma source_id :
    (chainMap A (sourceD F (𝟭 T))).Qiso :=
  source_qiso A _ _ (fun _ => (initialContract A Under.mkIdInitial).aug_qiso)

lemma target_id :
    (chainMap A (targetD (𝟭 T) G)).Qiso :=
  target_qiso A _ _ (fun _ => (terminalContract A Over.mkIdTerminal).aug_qiso)

end Bridge
open Bridge

public theorem quillenA (F : C ⥤ D)
    (h : ∀ d : D, (aug A (nerve (CostructuredArrow F d))).Qiso) :
    (chainMap A (nerveMap F)).Qiso := by
  have hc : (chainMap A (compare F (𝟭 D))).Qiso := by
    apply (target_id A (𝟭 D)).cancel_left
    rw [← chainMap_comp]
    exact target_qiso A F (𝟭 D) h
  apply (source_id A F).cancel_right
  have e : sourceD F (𝟭 D) ≫ nerveMap F =
      compare F (𝟭 D) ≫ sourceD (𝟭 D) (𝟭 D) := rfl
  rw [← chainMap_comp, e, chainMap_comp]
  exact (source_id A _).comp hc

public theorem quillenA_dual (G : C ⥤ D)
    (h : ∀ d : D, (aug A (nerve (StructuredArrow d G))).Qiso) :
    (chainMap A (nerveMap G)).Qiso := by
  have hc : (chainMap A (compare (𝟭 D) G)).Qiso := by
    apply (source_id A (𝟭 D)).cancel_left
    rw [← chainMap_comp]
    exact source_qiso A (𝟭 D) G h
  apply (target_id A G).cancel_right
  have e : targetD (𝟭 D) G ≫ nerveMap G =
      compare (𝟭 D) G ≫ targetD (𝟭 D) (𝟭 D) := rfl
  rw [← chainMap_comp, e, chainMap_comp]
  exact (target_id A _).comp hc

end OAI.NumberTheory.Transcendence.SC
