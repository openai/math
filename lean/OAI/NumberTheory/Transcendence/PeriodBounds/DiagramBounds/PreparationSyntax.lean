module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ResidueExpressions
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.HodgeVariation


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open VolumeComparison
open scoped unitInterval

inductive Pile
  | one
  | join (p q : Pile)

/-- Syntax retained when fixing the form of inputs. A natural number
tags a color (block). -/
inductive SeedLeafForm
  | known (p : Pile) (a : ResidueForm)
  | shot (color : ℕ) (a : ResidueForm)
  | tensor (a b : SeedLeafForm)
  | perm (a : SeedLeafForm)

abbrev Menu := Rope Unit SeedLeafForm

namespace Menu

def known (p : Pile) (a : ResidueForm) : Menu := .leaf (.known p a)
def shot (color : ℕ) (a : ResidueForm) : Menu := .leaf (.shot color a)
def blend (t : I) (f g : Menu) : Menu := .seg (fun _ => t) f g
def perm (f : Menu) : Menu := f.map .perm
def tensor (f g : Menu) : Menu := f.bi SeedLeafForm.tensor g

end Menu

variable [Digit]

/-- Gate slots. -/
structure SeedTable where
  Tag : Type
  M : Tag → Type
  E : Tag → Type
  [alphaM : ∀ i, Alphabet (M i)]
  [alphaE : ∀ i, Alphabet (E i)]
  color : Tag → ℕ

attribute [instance] SeedTable.alphaM SeedTable.alphaE

inductive SeedLeaf (P : SeedTable) : (X : Type) → [Alphabet X] → Pile → Type 1
  | known {X : Type} [Alphabet X] (p : Pile) (a : SeedExpr X) : SeedLeaf P X p
  | shot (i : P.Tag) (e : SeedExpr (P.E i)) : SeedLeaf P (P.M i × P.E i) .one
  | tensor {X Y : Type} [Alphabet X] [Alphabet Y] {p q : Pile}
      (a : SeedLeaf P X p) (b : SeedLeaf P Y q) : SeedLeaf P (X × Y) (.join p q)
  | perm {X Y : Type} [Alphabet X] [Alphabet Y] {p : Pile}
      (e : X ≃ Y) (a : SeedLeaf P X p) : SeedLeaf P Y p

abbrev SeedTree (P : SeedTable) (X : Type) [Alphabet X] (p : Pile) :=
  Rope Unit (SeedLeaf P X p)

variable {P : SeedTable}

@[simp] def SeedLeaf.form : {X : Type} → [Alphabet X] → {p : Pile} → SeedLeaf P X p → SeedLeafForm
  | _, _, _, @SeedLeaf.known (_) _ _ (_) p a => .known p a.form
  | _, _, _, .shot i e => .shot (P.color i) e.form
  | _, _, _, @SeedLeaf.tensor (_) _ _ _ (_) (_) _ _ a b => .tensor a.form b.form
  | _, _, _, @SeedLeaf.perm (_) _ _ _ (_) (_) _ _ a => .perm a.form

namespace SeedTree

variable {X Y : Type} [Alphabet X] [Alphabet Y] {p q : Pile}

def menu (a : SeedTree P X p) : Menu := a.map SeedLeaf.form

def known (p : Pile) (a : SeedExpr X) : SeedTree P X p := .leaf (.known p a)

def shot (i : P.Tag) (e : SeedExpr (P.E i)) : SeedTree P (P.M i × P.E i) .one :=
  .leaf (.shot i e)

def blend (t : I) (a b : SeedTree P X p) : SeedTree P X p :=
  .seg (fun _ => t) a b

def tensor (a : SeedTree P X p) (b : SeedTree P Y q) : SeedTree P (X × Y) (.join p q) :=
  a.bi SeedLeaf.tensor b

def perm (e : X ≃ Y) (a : SeedTree P X p) : SeedTree P Y p :=
  a.map (SeedLeaf.perm e)

@[simp] lemma menu_known (a : SeedExpr X) :
    (known p a : SeedTree P X p).menu = .known p a.form := rfl

@[simp] lemma menu_shot (i : P.Tag) (e : SeedExpr (P.E i)) :
    (shot i e).menu = .shot (P.color i) e.form := rfl

@[simp] lemma menu_blend (t : I) (a b : SeedTree P X p) :
    (blend t a b).menu = .blend t a.menu b.menu := rfl

@[simp] lemma menu_perm (e : X ≃ Y) (a : SeedTree P X p) :
    (perm e a).menu = .perm a.menu := by
  unfold perm menu Menu.perm
  induction a <;> simp [*]

@[simp] lemma menu_tensor (a : SeedTree P X p) (b : SeedTree P Y q) :
    (tensor a b).menu = .tensor a.menu b.menu := by
  unfold tensor menu Menu.tensor Rope.bi
  induction a with
  | leaf a => induction b <;> simp_all
  | seg => simp [*]

end SeedTree

/-! ## Compilation from Pot

The mode layout is predetermined by forms.
-/

namespace Menu

def idle (p : Pile) : Menu := .known p (.tile 0)

def splice (p q : Pile) (t : I) (a b : Menu) : Menu :=
  .blend t (.perm (.tensor a (.idle q))) (.perm (.tensor (.idle p) b))

end Menu

namespace SeedTree

variable {X : Type} [Alphabet X] {p q : Pile}

def idle (p : Pile) : SeedTree P Unit p := .known p (.tile _ 0)

@[simp] theorem menu_idle : (idle (P := P) p).menu = .idle p := rfl

def splice (t : I) (a : SeedTree P X p) (b : SeedTree P X q) :
    SeedTree P X (.join p q) :=
  .blend t
    (.perm (Equiv.prodPUnit _) (.tensor a (.idle q)))
    (.perm (Equiv.punitProd _) (.tensor (.idle p) b))

@[simp] theorem menu_splice (t : I) (a : SeedTree P X p) (b : SeedTree P X q) :
    (splice t a b).menu = .splice p q t a.menu b.menu := by
  simp [splice, Menu.splice]

end SeedTree

@[simp] def cookPile (p : Pile) : ResidueForm → Pile
  | .src => p
  | .tile _ => .one
  | .perm f => cookPile p f
  | .tensor f g | .seg _ f g => .join (cookPile p f) (cookPile p g)

@[simp] def cookMenu (p : Pile) (m : Menu) : ResidueForm → Menu
  | .src => m
  | .tile t => .known .one (.tile t)
  | .perm f => .perm (cookMenu p m f)
  | .tensor f g => .tensor (cookMenu p m f) (cookMenu p m g)
  | .seg t f g => .splice (cookPile p f) (cookPile p g) t
      (cookMenu p m f) (cookMenu p m g)

variable {Z : Type} [Alphabet Z] {p : Pile}

/-- Compile with a meal in place of the source. -/
def cook (a : SeedTree P Z p) :
    {X : Type} → [Alphabet X] → (b : Pot Z X) → SeedTree P X (cookPile p b.form)
  | _, _, .src => a
  | _, _, @Pot.tile (_) _ (_) _ (_) t => .known .one (.tile _ t)
  | _, _, @Pot.perm (_) _ (_) _ _ (_) (_) e b => .perm e (cook a b)
  | _, _, @Pot.tensor (_) _ (_) _ _ (_) (_) b c => .tensor (cook a b) (cook a c)
  | _, _, @Pot.seg (_) _ (_) _ (_) t b c => .splice t (cook a b) (cook a c)

theorem menu_cook {X : Type} [Alphabet X] (a : SeedTree P Z p) (b : Pot Z X) :
    (cook a b).menu = cookMenu p a.menu b.form := by
  induction b <;> simp [cook, *]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
