module

public import OAI.NumberTheory.Langlands.SGPi0
public import Mathlib.Data.Finsupp.Basic

/-!
# Labelling an additive tensor category by a symmetric monoidal groupoid

Interface (Papers 1 and 7). Given `C : Ac` with `[Tensor C]`, and `G : SG`, we construct
an additive tensor category in which **pure** objects have a base in `C` and a label
in `G`. Hom between pure objects is the direct sum of copies of the base Hom indexed
by gates between the labels. Tensor product preserves purity; so does biproduct
between objects with isomorphic labels (the label of the biproduct is taken to be
the first label). Objects are formal expressions, and we keep the following definitional
equalities:

* Base and label strictly preserve unit and tensor.
* Base of biproduct is biproduct of bases; label of biproduct is left label.

Work with `(L : LabelCat C G) [L.Law]`, so you can write

* `X : L.cat` and `hX : L.Pure X`, `L.base X`, `L.lab X`.
* `L.atom A s` (pure object with base `A` and label `s`).
* `L.decode hX hY`: additive equivalence **from** categorical arrows
  **to** formal sums.
* `L.single hX hY g f` inserting a base arrow `f` at gate `g`.

`LabelCat.Available` is the proposition (proof in separate file) attesting existence
of lawful implementations. See `LabelCat.LabelCatBasic` for more API and
`OAI.NumberTheory.Langlands.LabelRows` for the rows instance.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

universe u v w
open scoped Ac
open SG

namespace LabelCat

/-- Object syntax; indices give the base and label (dummy for non-pure objects). -/
inductive Expr (C : Ac.{u}) [Tensor C] (G : SG.{v,w}) : C → G → Type (max u v w)
  | zero : Expr C G 0 G.one
  | one : Expr C G (tUnit C) G.one
  | atom (A s) : Expr C G A s
  | sum {A B s t} : Expr C G A s → Expr C G B t → Expr C G (bip A B) s
  | mul {A B s t} : Expr C G A s → Expr C G B t → Expr C G (A ⊗ₒ B) (s ⋄₉ t)

namespace Expr

variable {C : Ac} [Tensor C] {G : SG} {D : Ac} [Tensor D]

def IsPure : ∀ {A s}, Expr C G A s → Prop
  | _, _, .zero => False
  | _, _, .one => True
  | _, _, .atom _ _ => True
  | _, _, @Expr.sum _ _ _ _ _ s t a b => IsPure a ∧ IsPure b ∧ cl s = cl t
  | _, _, .mul a b => IsPure a ∧ IsPure b

-- Use explicit recursor for speed.
def eval (ι : C → G → D) {A s} (a : Expr C G A s) : D :=
  Expr.rec (motive := fun _ _ _ => D) 0 (tUnit D) ι
    (fun _ _ => bip) (fun _ _ => tObj) a

end Expr
end LabelCat

/-- Implementation data. Use with `[L.Law]`. -/
structure LabelCat (C : Ac.{u}) [Tensor C] (G : SG.{v,w}) where
  D : Ac.{max u v w}
  [tensorD : Tensor D]
  emb : C → G → D
  decodeAux :
    ∀ {A B s t} (a : LabelCat.Expr C G A s) (b : LabelCat.Expr C G B t),
      a.IsPure → b.IsPure →
      (Mor (a.eval emb) (b.eval emb) ≃+ (GA s t →₀ Mor A B))

namespace LabelCat

attribute [instance] tensorD

variable {C : Ac.{u}} [Tensor C] {G : SG.{v,w}} (L : LabelCat C G)

structure Obj (L : LabelCat C G) where
  base : C
  lab : G
  expr : Expr C G base lab

def eval (X : L.Obj) : L.D := X.expr.eval L.emb

/-- The labelled category. -/
@[instance_reducible]
def cat : Ac where
  Carrier := L.Obj
  Hom X Y := Mor (L.eval X) (L.eval Y)
  id X := aid (L.eval X)
  seq := Mor.seq
  id_seq := Mor.aid_seq
  seq_id := Mor.seq_aid
  seq_assoc := Mor.seq_assoc
  add_seq := Mor.add_seq
  seq_add := Mor.seq_add
  zero := ⟨_, _, .zero⟩
  id_zero := Mor.aid_zero L.D
  plus X Y := ⟨_, _, .sum X.expr Y.expr⟩
  fst {X Y} := bip.fst (X := L.eval X) (Y := L.eval Y)
  snd {X Y} := bip.snd (X := L.eval X) (Y := L.eval Y)
  inl {X Y} := bip.inl (X := L.eval X) (Y := L.eval Y)
  inr {X Y} := bip.inr (X := L.eval X) (Y := L.eval Y)
  inl_fst X Y := bip.inl_fst (L.eval X) (L.eval Y)
  inl_snd X Y := bip.inl_snd (L.eval X) (L.eval Y)
  inr_fst X Y := bip.inr_fst (L.eval X) (L.eval Y)
  inr_snd X Y := bip.inr_snd (L.eval X) (L.eval Y)
  total X Y := bip.total (L.eval X) (L.eval Y)

variable {X X' Y Y' Z : L.cat}

def evalMor (f : Mor X Y) : Mor (L.eval X) (L.eval Y) := f

def ofIso (i : IsoA (L.eval X) (L.eval Y)) : IsoA X Y :=
  ⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩

@[instance_reducible] def base (X : L.cat) : C := Obj.base X
@[instance_reducible] def lab (X : L.cat) : G := Obj.lab X

instance : Tensor L.cat where
  tObj X Y := ⟨L.base X ⊗ₒ L.base Y, L.lab X ⋄₉ L.lab Y, .mul (Obj.expr X) (Obj.expr Y)⟩
  tMap f g := L.evalMor f ⊗ₐ L.evalMor g
  tMap_aid X Y := tMap_aid (L.eval X) (L.eval Y)
  tMap_seq f f' g g' :=
    tMap_seq (L.evalMor f) (L.evalMor f') (L.evalMor g) (L.evalMor g')
  add_tMap f f' g := add_tMap (L.evalMor f) (L.evalMor f') (L.evalMor g)
  tMap_add f g g' := tMap_add (L.evalMor f) (L.evalMor g) (L.evalMor g')
  tAssoc X Y Z := L.ofIso (tAssoc (L.eval X) (L.eval Y) (L.eval Z))
  tAssoc_nat f g h := tAssoc_nat (L.evalMor f) (L.evalMor g) (L.evalMor h)
  tPentagon W X Y Z := tPentagon (L.eval W) (L.eval X) (L.eval Y) (L.eval Z)
  tBraid X Y := L.ofIso (tBraid (L.eval X) (L.eval Y))
  tBraid_nat f g := tBraid_nat (L.evalMor f) (L.evalMor g)
  tSymmetry X Y := tSymmetry (L.eval X) (L.eval Y)
  tHexagon X Y Z := tHexagon (L.eval X) (L.eval Y) (L.eval Z)
  tUnit := ⟨_, _, .one⟩
  tLUnit X := L.ofIso (tLUnit (L.eval X))
  tRUnit X := L.ofIso (tRUnit (L.eval X))
  tLUnit_nat f := tLUnit_nat (L.evalMor f)
  tRUnit_nat f := tRUnit_nat (L.evalMor f)
  tTriangle X Y := tTriangle (L.eval X) (L.eval Y)

@[instance_reducible]
def atom (A : C) (s : G) : L.cat := ⟨A, s, .atom A s⟩

theorem base_atom (A : C) (s : G) : L.base (L.atom A s) = A := rfl
theorem lab_atom (A : C) (s : G) : L.lab (L.atom A s) = s := rfl
theorem base_unit : L.base (tUnit _) = tUnit C := rfl
theorem lab_unit : L.lab (tUnit _) = G.one := rfl
theorem base_tensor (X Y : L.cat) : L.base (X ⊗ₒ Y) = L.base X ⊗ₒ L.base Y := rfl
theorem lab_tensor (X Y : L.cat) : L.lab (X ⊗ₒ Y) = L.lab X ⋄₉ L.lab Y := rfl
theorem base_bip (X Y : L.cat) : L.base (bip X Y) = bip (L.base X) (L.base Y) := rfl
theorem lab_bip (X Y : L.cat) : L.lab (bip X Y) = L.lab X := rfl

def Pure (X : L.cat) : Prop := (Obj.expr X).IsPure

@[simp] theorem pure_atom (A : C) (s : G) : L.Pure (L.atom A s) := trivial
@[simp] theorem pure_unit : L.Pure (tUnit _) := trivial
theorem pure_tensor : L.Pure (X ⊗ₒ Y) ↔ L.Pure X ∧ L.Pure Y := Iff.rfl
theorem pure_bip :
    L.Pure (bip X Y) ↔ L.Pure X ∧ L.Pure Y ∧ cl (L.lab X) = cl (L.lab Y) := Iff.rfl

section
variable {L}
theorem Pure.mul (hX : L.Pure X) (hY : L.Pure Y) : L.Pure (X ⊗ₒ Y) := ⟨hX, hY⟩
theorem Pure.sum (hX : L.Pure X) (hY : L.Pure Y) (h : cl (L.lab X) = cl (L.lab Y)) :
    L.Pure (bip X Y) := ⟨hX, hY, h⟩
end

def decode (hX : L.Pure X) (hY : L.Pure Y) :
    Mor X Y ≃+ (GA (L.lab X) (L.lab Y) →₀ Mor (L.base X) (L.base Y)) :=
  L.decodeAux (Obj.expr X) (Obj.expr Y) hX hY

def single (hX : L.Pure X) (hY : L.Pure Y) (g : GA (L.lab X) (L.lab Y)) :
    Mor (L.base X) (L.base Y) →+ Mor X Y :=
  (L.decode hX hY).symm.toAddMonoidHom.comp (Finsupp.singleAddHom g)

/-- Laws: single arrows respect composition and all structure. -/
class Law (L : LabelCat C G) : Prop where
  aid_eq : ∀ {X} (hX : L.Pure X),
    aid X = L.single hX hX (.id _) (aid _)
  single_seq : ∀ {X Y Z} (hX : L.Pure X) (hY : L.Pure Y) (hZ : L.Pure Z) g f g' f',
    L.single hX hY g f ≫ₐ L.single hY hZ g' f' =
      L.single hX hZ (g ≫₉ g') (f ≫ₐ f')
  single_tensor : ∀ {X X' Y Y'} (hX : L.Pure X) (hX' : L.Pure X')
      (hY : L.Pure Y) (hY' : L.Pure Y') g f g' f',
    L.single hX hX' g f ⊗ₐ L.single hY hY' g' f' =
      L.single (hX.mul hY) (hX'.mul hY') (g ⊗₉ g') (f ⊗ₐ f')
  assoc_eq : ∀ {X Y Z} (hX : L.Pure X) (hY : L.Pure Y) (hZ : L.Pure Z),
    (tAssoc X Y Z).hom = L.single ((hX.mul hY).mul hZ) (hX.mul (hY.mul hZ))
      (.assoc (L.lab X) (L.lab Y) (L.lab Z))
      (tAssoc (L.base X) (L.base Y) (L.base Z)).hom
  braid_eq : ∀ {X Y} (hX : L.Pure X) (hY : L.Pure Y),
    (tBraid X Y).hom = L.single (hX.mul hY) (hY.mul hX)
      (.braid (L.lab X) (L.lab Y)) (tBraid (L.base X) (L.base Y)).hom
  lunit_eq : ∀ {X} (hX : L.Pure X),
    (tLUnit X).hom = L.single (L.pure_unit.mul hX) hX
      (.lUnit (L.lab X)) (tLUnit (L.base X)).hom
  runit_eq : ∀ {X} (hX : L.Pure X),
    (tRUnit X).hom = L.single (hX.mul L.pure_unit) hX
      (.rUnit (L.lab X)) (tRUnit (L.base X)).hom
  fst_eq : ∀ {X Y} (hX : L.Pure X) (hY : L.Pure Y) (h : cl (L.lab X) = cl (L.lab Y)),
    bip.fst (X := X) (Y := Y) = L.single (hX.sum hY h) hX (.id (L.lab X))
      (bip.fst (X := L.base X) (Y := L.base Y))
  snd_eq : ∀ {X Y} (hX : L.Pure X) (hY : L.Pure Y) (h : cl (L.lab X) = cl (L.lab Y)),
    bip.snd (X := X) (Y := Y) = L.single (hX.sum hY h) hY (.link h)
      (bip.snd (X := L.base X) (Y := L.base Y))
  inl_eq : ∀ {X Y} (hX : L.Pure X) (hY : L.Pure Y) (h : cl (L.lab X) = cl (L.lab Y)),
    bip.inl (X := X) (Y := Y) = L.single hX (hX.sum hY h) (.id (L.lab X))
      (bip.inl (X := L.base X) (Y := L.base Y))
  inr_eq : ∀ {X Y} (hX : L.Pure X) (hY : L.Pure Y) (h : cl (L.lab X) = cl (L.lab Y)),
    bip.inr (X := X) (Y := Y) = L.single hY (hX.sum hY h) (.link h.symm)
      (bip.inr (X := L.base X) (Y := L.base Y))

export Law (aid_eq single_seq single_tensor assoc_eq braid_eq lunit_eq runit_eq
  fst_eq snd_eq inl_eq inr_eq)

/-- Existence statement at fixed universe triple. -/
def Available : Prop :=
  ∀ (C : Ac.{u}) [Tensor C] (G : SG.{v,w}), ∃ L : LabelCat C G, L.Law

end LabelCat
end OAI.NumberTheory.Langlands
