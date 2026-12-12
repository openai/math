module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Prism
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Alexander
public import OAI.NumberTheory.Transcendence.Geo.Cx.AcyclicModels

/-!
# Bisimplicial objects

Notation for diagonals, rows, and chains on bisimplicial abelian
groups. We prove uniqueness up to natural homotopy of natural
endomorphisms of diagonal chains which agree on degree zero. This
will be used in the Eilenberg–Zilber comparison.
-/

noncomputable section
open CategoryTheory Simplicial Opposite

namespace OAI.NumberTheory.Transcendence.SC
open Cx

universe u
variable {a b c n : ℕ}

@[expose] public section

@[implicit_reducible]
def simpFunctor : SimplicialObject AddCommGrpCat ⥤ Cx where
  obj := simpCx
  map := simpMap
  map_id _ := simpMap_id
  map_comp := simpMap_comp

instance : simpFunctor.Additive where
  map_add := by
    intro X Y f g
    change simpMap (f + g) = simpMap f + simpMap g
    apply simp_ext
    intro n x
    simp

abbrev BiIndex := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ

/-- Bisimplicial objects. -/
abbrev Bi (C : Type*) [Category* C] := BiIndex ⥤ C

namespace Bi

abbrev ij (a b : ℕ) : BiIndex := (op ⦋a⦌, op ⦋b⦌)

section
variable {C : Type*} [Category* C] (X : Bi C)

/-- The diagonal. -/
@[implicit_reducible]
def diag : SimplicialObject C :=
  Functor.diag _ ⋙ X

def diagMap {X Y : Bi C} (f : X ⟶ Y) : X.diag ⟶ Y.diag :=
  Functor.whiskerLeft _ f

/-- The row diagram in the first (horizontal) index. -/
@[implicit_reducible]
def rows : SimplicialObject (SimplicialObject C) := Functor.curry.obj X

def rowsMap {X Y : Bi C} (f : X ⟶ Y) : X.rows ⟶ Y.rows := Functor.curry.map f

@[implicit_reducible]
def row (a : ℕ) : SimplicialObject C := (rows X).obj (op ⦋a⦌)

def rowMap {X Y : Bi C} (f : X ⟶ Y) (a : ℕ) : X.row a ⟶ Y.row a :=
  (rowsMap f).app _

@[implicit_reducible]
def swap : Bi C := (Prod.braiding _ _).functor ⋙ X

def swapMap {X Y : Bi C} (f : X ⟶ Y) : X.swap ⟶ Y.swap :=
  Functor.whiskerLeft _ f

lemma swap_swap : X.swap.swap = X := rfl
lemma diag_swap : X.swap.diag = X.diag := rfl

end

variable (X : Bi AddCommGrpCat.{u})
  {a' b' : ℕ} {i : ℤ}

/-- The diagonal complex. -/
abbrev diagCx := simpCx X.diag

abbrev dmap {X Y : Bi AddCommGrpCat.{u}} (f : X ⟶ Y) : X.diagCx ⟶ₖ Y.diagCx :=
  simpMap (diagMap f)

/-- Pull back in both variables. -/
def pull (α : ⦋a'⦌ ⟶ ⦋a⦌) (β : ⦋b'⦌ ⟶ ⦋b⦌) :
    X.obj (ij a b) →+ X.obj (ij a' b') :=
  (X.map (Prod.mkHom α.op β.op)).hom

@[simp] lemma pull_id (x : X.obj (ij a b)) : X.pull (𝟙 _) (𝟙 _) x = x :=
  ConcreteCategory.congr_hom (X.map_id _) x

lemma pull_pull {a'' b''} (α : ⦋a'⦌ ⟶ ⦋a⦌) (β : ⦋b'⦌ ⟶ ⦋b⦌)
    (α' : ⦋a''⦌ ⟶ ⦋a'⦌) (β' : ⦋b''⦌ ⟶ ⦋b'⦌) (x : X.obj (ij a b)) :
    X.pull α' β' (X.pull α β x) = X.pull (α' ≫ α) (β' ≫ β) x :=
  ConcreteCategory.congr_hom (X.map_comp (Prod.mkHom α.op β.op)
    (Prod.mkHom α'.op β'.op)).symm x

lemma app_pull {X Y : Bi AddCommGrpCat.{u}} (f : X ⟶ Y)
    (α : ⦋a'⦌ ⟶ ⦋a⦌) (β : ⦋b'⦌ ⟶ ⦋b⦌) (x : X.obj (ij a b)) :
    f.app _ (X.pull α β x) = Y.pull α β (f.app _ x) :=
  NatTrans.naturality_apply _ _ _

def dplace (h : -(n:ℤ)=i) : X.obj (ij n n) ≃+ X.diagCx.E i := place X.diag h

lemma dmap_dplace {X Y : Bi AddCommGrpCat.{u}} (f : X ⟶ Y)
    (h : -(n:ℤ)=i) (x : X.obj (ij n n)) :
    (dmap f).f i (X.dplace h x) = Y.dplace h (f.app _ x) :=
  simpMap_place (diagMap f) h x

@[implicit_reducible]
def diagF : Bi AddCommGrpCat.{u} ⥤ Cx where
  obj X := X.diagCx
  map f := dmap f
  map_id _ := simpMap_id
  map_comp f g := simpMap_comp (diagMap f) (diagMap g)

instance : diagF.Additive where
  map_add := fun {_ _ f g} => simpFunctor.map_add (f := diagMap f) (g := diagMap g)

/-- The diagonal-complex term in representability arguments. -/
def termPlace (h : -(n:ℤ)=i) :
    X.obj (ij n n) ≃+ ((AcyclicModels.term diagF i).obj X) :=
  X.dplace h

end Bi
end

namespace Corep

variable {I : Type} [SmallCategory I] (i : I)

abbrev freeRep : I ⥤ AddCommGrpCat.{u} :=
  coyoneda.obj (op i) ⋙ copower (ULift.{u} ℤ)

def basis {j} (f : i ⟶ j) (n : ℤ) : (freeRep.{u} i).obj j := Finsupp.single f (ULift.up n)

lemma map_basis {j k} (g : j ⟶ k) (f : i ⟶ j) (n : ℤ) :
    (freeRep.{u} i).map g (basis i f n) = basis i (f ≫ g) n :=
  Finsupp.mapDomain_single (f := (coyoneda.obj (op i)).map g)

@[elab_as_elim]
lemma induction {i j : I} {P : (freeRep.{u} i).obj j → Prop} (x : (freeRep i).obj j)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (basis : ∀ f n, P (basis i f n)) : P x :=
  Finsupp.induction_linear x zero add (fun f z => basis f z.down)

variable (X : I ⥤ AddCommGrpCat.{u})

def evalAt (x : X.obj i) (j : I) : (freeRep.{u} i).obj j →+ X.obj j :=
  Finsupp.liftAddHom (fun f : i ⟶ j =>
    (AddMonoidHom.smul.flip (X.map f x)).comp AddEquiv.ulift.toAddMonoidHom)

lemma eval_basis (x : X.obj i) {j} (f : i ⟶ j) (n : ℤ) :
    evalAt i X x j (basis i f n) = n • X.map f x := by
  erw [evalAt, basis, Finsupp.liftAddHom_apply_single]; rfl

def desc (x : X.obj i) : freeRep i ⟶ X where
  app j := AddCommGrpCat.ofHom (evalAt i X x j)
  naturality j k g := by
    ext z
    induction z using Corep.induction with
    | zero => simp
    | add _ _ h h' => rw [map_add, map_add, h, h']
    | basis =>
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, map_basis]
      change evalAt i X x k _ = X.map g (evalAt i X x j _)
      rw [eval_basis, eval_basis, map_zsmul, X.map_comp]; rfl

lemma desc_basis (x : X.obj i) {j} (f : i ⟶ j) (n : ℤ) :
    (desc i X x).app j (basis i f n) = n • X.map f x := eval_basis ..

def lift : X.obj i →+ (freeRep i ⟶ X) :=
  AddMonoidHom.mk' (desc i X) (by
    intro x y
    ext j z
    induction z using Corep.induction with
    | zero => simp
    | add _ _ h h' => rw [map_add, map_add, h, h']
    | basis f n =>
      change (desc i X (x + y)).app j (basis i f n) =
        (desc i X x).app j (basis i f n) + (desc i X y).app j (basis i f n)
      rw [desc_basis, desc_basis, desc_basis, map_add, smul_add])

lemma ret (x : X.obj i) :
    (lift i X x).app i (basis i (𝟙 i) 1) = x := by
  simpa using! desc_basis i X x (𝟙 i) 1

variable {X}
lemma natural {Y} (f : X ⟶ Y) (x : X.obj i) :
    lift i Y (f.app i x) = lift i X x ≫ f := by
  change desc i Y _ = desc i X _ ≫ f
  ext j z
  induction z using Corep.induction with
  | zero => simp
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | basis g n =>
    change (desc i Y (f.app i x)).app j (basis i g n) =
      f.app j ((desc i X x).app j (basis i g n))
    rw [desc_basis, desc_basis, map_zsmul, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, f.naturality]

end Corep

namespace Bi

abbrev model (n : ℕ) : Bi AddCommGrpCat.{u} :=
  Corep.freeRep (ij n n)

open AcyclicModels

lemma lifts (i : ℤ) (hi : i ≤ 0) :
    Lifts model (term diagF i) (differential diagF.{u} i) := by
  let n := (-i).toNat
  have e : -(n:ℤ) = i := by dsimp [n]; omega
  apply Lifts.of_corep n
    ((model n).termPlace e (Corep.basis _ (𝟙 _) 1))
    (fun X => (Corep.lift _ X).comp (X.termPlace e).symm.toAddMonoidHom)
  · intro X Y f z
    obtain ⟨x,rfl⟩ := (X.termPlace e).surjective z
    have h : (term diagF i).map f (X.termPlace e x) = Y.termPlace e (f.app _ x) :=
      dmap_dplace f e x
    simp only [h, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
    exact Corep.natural _ _ _
  · intro X z
    obtain ⟨x,rfl⟩ := (X.termPlace e).surjective z
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
    exact (dmap_dplace _ e _).trans (congrArg (X.dplace e) (Corep.ret _ X _))

abbrev square (n : ℕ) : SSet :=
  diag (coyoneda.obj (op (ij n n)))

open SimplexCategory Sh

def prepend {n a} (x : (square n) _⦋a⦌) : (square n) _⦋a+1⦌ :=
  Prod.mkHom (stay x.1.unop).op (stay x.2.unop).op

def start (n) : (square n) _⦋0⦌ :=
  Prod.mkHom (SimplexCategory.const _ _ 0).op (SimplexCategory.const _ _ 0).op

lemma stay_base (α : ⦋0⦌ ⟶ ⦋n⦌) : δ 1 ≫ stay α = SimplexCategory.const _ _ 0 := by
  refine Sh.ext fun i => ?_
  rw [@Subsingleton.elim (Fin 1) _ i 0]
  change Sh.val (stay α) 0 = 0
  simp

lemma stay_step (i : Fin (a+2)) (α : ⦋a+1⦌ ⟶ ⦋n⦌) :
    δ i.succ ≫ stay α = stay (δ i ≫ α) := by rw [Sh.δ_succ, step_stay]

def contract (n : ℕ) (A : Type*) [AddCommGroup A] :
    Contraction A (X := square n) (start n) := by
  refine (Cx.Homotopy.ofEq (chainMap_id A).symm).trans ?_
  exact coneHomotopy A (𝟙 (square n)) (start n) (fun _ => prepend)
    (fun _ _ => Prod.ext (Quiver.Hom.unop_inj (δ_zero_stay _)) (Quiver.Hom.unop_inj (δ_zero_stay _)))
    (fun _ => Prod.ext (Quiver.Hom.unop_inj (stay_base _)) (Quiver.Hom.unop_inj (stay_base _)))
    (fun _ i _ => Prod.ext (Quiver.Hom.unop_inj (stay_step i _)) (Quiver.Hom.unop_inj (stay_step i _)))

lemma acyclic (n : ℕ) (i : ℤ) (hi : i < 0) :
    Subsingleton ((diagF.obj (model.{u} n)).H i) := by
  have := single.subsingleton (A := ULift.{u} ℤ) hi.ne
  exact ((contract n (ULift.{u} ℤ)).aug_qiso i).1.subsingleton

/-- Natural homotopy uniqueness for endomorphisms of the diagonal
complex. -/
public theorem diag_homotopic (f g : diagF ⟶ diagF)
    (h : ∀ X, (f.app X).H 0 = (g.app X).H 0) :
    Nonempty (HomotopyF f g) :=
  homotopic 0 f g model (fun _ => simpCx_isLE _) lifts acyclic (fun _ => h _)

end Bi

@[expose] public section

namespace Bi
open SimplexCategory

variable (X : Bi AddCommGrpCat.{u})

def db : X.obj (ij (n+1) (n+1)) →+ X.obj (ij n n) :=
  boundary X.diag
def vb : X.obj (ij a (b+1)) →+ X.obj (ij a b) :=
  boundary (X.row a)
def hb : X.obj (ij (a+1) b) →+ X.obj (ij a b) :=
  boundary (X.swap.row b)

lemma db_apply (x : X.obj (ij (n+1) (n+1))) :
    X.db x = Semi.alt fun i => X.pull (δ i) (δ i) x :=
  boundary_apply X.diag _
lemma vb_apply (x : X.obj (ij a (b+1))) :
    X.vb x = Semi.alt fun i => X.pull (𝟙 _) (δ i) x :=
  boundary_apply (X.row a) _
lemma hb_apply (x : X.obj (ij (a+1) b)) :
    X.hb x = Semi.alt fun i => X.pull (δ i) (𝟙 _) x :=
  boundary_apply (X.swap.row b) _

lemma d_dplace {i j : ℤ} (h : i+1=j) (hi : -((n+1:ℕ):ℤ)=i)
    (x : X.obj (ij (n+1) (n+1))) :
    X.diagCx.d h (X.dplace hi x) = X.dplace (by omega) (X.db x) :=
  d_place X.diag h hi _

def cut (h : a+b=n) : X.obj (ij n n) →+ X.obj (ij a b) :=
  X.pull (front h) (back h)

lemma cut_db (h : a+b=n) (x : X.obj (ij (n+1) (n+1))) :
    X.cut h (X.db x) =
      X.hb (X.cut (by omega) x) + sign a • X.vb (X.cut (by omega) x) := by
  simp only [db_apply, hb_apply, vb_apply, cut, Semi.map_alt, pull_pull, Category.id_comp]
  exact alt_aw h _ _ (fun f g => X.pull f g x)

/-- Shuffle operation on a bisimplicial abelian group. -/
def shuffle (h : a+b=n) : X.obj (ij a b) →+ X.obj (ij n n) :=
  AddMonoidHom.mk' (fun x => sh h (fun α β => X.pull α β x)) fun x y => by simp [sh_add']

lemma shuffle_apply (h : a+b=n) (x : X.obj (ij a b)) :
    X.shuffle h x = sh h (fun α β => X.pull α β x) := rfl

lemma shuffle_left (x : X.obj (ij 0 b)) :
    X.shuffle (Nat.zero_add b) x = X.pull (collapse _) (𝟙 _) x := by
  rw [shuffle_apply, sh_zero_left]
lemma shuffle_right (x : X.obj (ij a 0)) :
    X.shuffle (Nat.add_zero a) x = X.pull (𝟙 _) (collapse _) x := by
  rw [shuffle_apply, sh_zero_right]

lemma shuffle_zero (x : X.obj (ij 0 0)) :
    X.shuffle (Nat.zero_add 0) x = x := by
  rw [shuffle_left, show collapse 0 = 𝟙 _ from Subsingleton.elim .., pull_id]

lemma cut_zero (x : X.obj (ij 0 0)) :
    X.cut (Nat.zero_add 0) x = x := by
  rw [cut, front_end, back_begin, pull_id]

lemma db_shuffle (h : a+1+(b+1)=n+1) (x : X.obj (ij (a+1) (b+1))) :
    X.db (X.shuffle h x) =
      X.shuffle (by omega) (X.hb x) + sign ((a+1:ℕ):ℤ) • X.shuffle (by omega) (X.vb x) := by
  simp only [shuffle_apply]
  simp only [map_sh X.db, db_apply, hb_apply, vb_apply, Semi.map_alt,
    pull_pull, Category.comp_id]
  exact sh_boundary h (fun α β => X.pull α β x)

lemma db_shuffle_left (x : X.obj (ij 0 (b+1))) :
    X.db (X.shuffle (Nat.zero_add _) x) = X.shuffle (Nat.zero_add _) (X.vb x) := by
  simp only [shuffle_left, db_apply, vb_apply, Semi.map_alt, pull_pull, comp_collapse,
    Category.id_comp, Category.comp_id]
lemma db_shuffle_right (x : X.obj (ij (a+1) 0)) :
    X.db (X.shuffle (Nat.add_zero _) x) = X.shuffle (Nat.add_zero _) (X.hb x) := by
  simp only [shuffle_right, db_apply, hb_apply, Semi.map_alt, pull_pull, comp_collapse,
    Category.id_comp, Category.comp_id]

variable {X} {Y : Bi AddCommGrpCat.{u}}

lemma app_cut (f : X ⟶ Y) (h : a+b=n) (x : X.obj (ij n n)) :
    f.app _ (X.cut h x) = Y.cut h (f.app _ x) :=
  app_pull ..

lemma app_shuffle (f : X ⟶ Y) (h : a+b=n) (x : X.obj (ij a b)) :
    f.app _ (X.shuffle h x) = Y.shuffle h (f.app _ x) := by
  simp only [shuffle_apply, map_sh, app_pull]

end Bi
end
end OAI.NumberTheory.Transcendence.SC
