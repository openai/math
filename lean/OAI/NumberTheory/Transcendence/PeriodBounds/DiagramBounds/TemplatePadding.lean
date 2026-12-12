module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Recentering


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

/-- Templates and their products and permutations only. -/
def AmbientSpace : ResidueForm → Prop
  | .tile _ => True
  | .tensor a b => AmbientSpace a ∧ AmbientSpace b
  | .perm a => AmbientSpace a
  | .src | .seg _ _ _ => False

/-- Right factors always template products/permutations.
Thus even distribution doesn't duplicate any input occurrences. -/
def SlimPot : ResidueForm → Prop
  | .tile _ | .src => True
  | .tensor a b => SlimPot a ∧ AmbientSpace b
  | .perm a => SlimPot a
  | .seg _ a b => SlimPot a ∧ SlimPot b

/-- Leftmost leaf uses input. -/
def Takes : ResidueForm → Prop
  | .tile _ => False
  | .src => True
  | .tensor a _ | .perm a | .seg _ a _ => Takes a

variable [Digit] {Z U X Y : Type} [Alphabet Z] [Alphabet U] [Alphabet X] [Alphabet Y]

/-- Explicit padding of a recipe, allocating a bank per leaf.
On each other leaf, bank is filled with the requisite auxiliary.
Allocation uses no particular structure of the auxiliary.
-/
inductive Padding (a : SeedExpr U) :
    {X V : Type} → [Alphabet X] → [Alphabet V] →
      Pot Z X → SeedExpr V → Pot (Z × U) (X × V) → Prop
  | src : Padding a .src a .src
  | tile (X : Type) [Alphabet X] (t : ℝ) :
      Padding a (.tile X t) a (.tensor (.tile X t) (a.pot _))
  | tensor {X V Y W : Type} [Alphabet X] [Alphabet V] [Alphabet Y] [Alphabet W]
      {p : Pot Z X} {p' : Pot Z Y} {b : SeedExpr V} {c : SeedExpr W} {q r} :
      Padding a p b q → Padding a p' c r →
      Padding a (.tensor p p') (.tensor b c)
        (.perm (invG assocG ⨟ (assocG ⨟ idG ⨷ swapG ⨟ invG assocG) ⨷ idG ⨟ assocG :
          (X ◇ V) ◇ Y ◇ W ⇝ (X ◇ Y) ◇ V ◇ W) (.tensor q r))
  | perm {X Y V : Type} [Alphabet X] [Alphabet Y] [Alphabet V]
      {p : Pot Z X} {b : SeedExpr V} {q} (e : X ≃ Y) :
      Padding a p b q →
      Padding a (.perm e p) b (.perm ((e : X ⇝ Y) ⨷ idG : X ◇ V ⇝ Y ◇ V) q)
  | seg {X V W : Type} [Alphabet X] [Alphabet V] [Alphabet W]
      {p p' : Pot Z X} {b : SeedExpr V} {c : SeedExpr W} {q r} (t : unitInterval) :
      Padding a p b q → Padding a p' c r →
      Padding a (.seg t p p') (.tensor b c)
        (.seg t (.perm (assocG : (X ◇ V) ◇ W ⇝ X ◇ V ◇ W) (.tensor q (c.pot _)))
          (.perm (assocG ⨟ idG ⨷ swapG : (X ◇ W) ◇ V ⇝ X ◇ V ◇ W) (.tensor r (b.pot _))))

/-- Padded preparation, before cooking. -/
structure PaddedSeed (Z Y : Type) [Alphabet Z] [Alphabet Y] where
  W : Type
  [alpha : Alphabet W]
  anc : SeedExpr W
  pot : Pot Z (Y × W)

attribute [instance] PaddedSeed.alpha

def PaddedSeed.dish {P : SeedTable} (m : PaddedSeed X Y) (p : Pile) (a : SeedTree P X p) : SeedPreparation P Y :=
  ⟨m.W, m.anc, _, cook a m.pot⟩

lemma PaddedSeed.dish_recipe {P : SeedTable} (m : PaddedSeed X Y) (p : Pile) (a : SeedTree P X p) :
    (m.dish p a).recipe = ⟨cookMenu p a.menu m.pot.form, m.anc.form, cookPile p m.pot.form⟩ :=
  congrArg (fun menu => Recipe.mk menu m.anc.form _) (menu_cook a m.pot)

/-- Wrapped according to the padding prescription, with exactly the
expected evaluation on padded inputs. -/
def PaddedSeed.Wrapped (raw : ResidueForm) (J : ℝ) (a : SeedExpr U) (m : PaddedSeed (Z × U) Y) : Prop :=
  SlimPot raw ∧ Takes raw ∧
  ∃ (R V : Type) (_ : Alphabet R) (_ : Alphabet V)
    (b : Pot Z (Y × R)) (v : SeedExpr V), ∃ c,
    b.form = raw ∧ Padding a b v c ∧
    (∀ {A : Arena} (G : Glow A) (z : G Z),
      c.eval G (z ⊠ a.eval G) = b.eval G z ⊠ v.eval G) ∧
    m = ⟨R × V, .tensor (.tile R J) v, .perm (assocG : (Y ◇ R) ◇ V ⇝ Y ◇ R ◇ V) c⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
