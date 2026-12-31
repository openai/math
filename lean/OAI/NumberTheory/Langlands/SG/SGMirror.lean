module

public import OAI.NumberTheory.Langlands.SG
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Viewing a symmetric monoidal groupoid through an ultraproduct

Objects represented by unique sequences, with strict product agreement.
Arrows represented by coordinate markings (a.e.). See `Row.Limit.RegLimit`
for use, `LabLens.Mirror` for the label instance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.SG
open Filter

variable {I : Type} (Gs : I → SG) (G : SG)

structure Shape where
  proj : G → ∀ i, Gs i
  unit : (fun i => (Gs i).one) = proj G.one
  prod (x y) : (fun i => proj x i ⋄₉ proj y i) = proj (x ⋄₉ y)

variable {Gs G}

namespace Shape

variable (S : Shape Gs G)

/-- A sequence certifiably equal to the one used to represent an object. -/
structure Cursor (x : G) where
  val : ∀ i, Gs i
  spec : val = S.proj x

abbrev base (x) : S.Cursor x := ⟨_, rfl⟩

abbrev empty : S.Cursor G.one := ⟨_, S.unit⟩

variable {S} {x y : G}

lemma Cursor.eq_base (a : S.Cursor x) : a = S.base x := by
  rcases a with ⟨_, rfl⟩
  rfl

instance : Subsingleton (S.Cursor x) := ⟨fun a b => a.eq_base.trans b.eq_base.symm⟩

abbrev Cursor.prod (a : S.Cursor x) (b : S.Cursor y) : S.Cursor (x ⋄₉ y) :=
  ⟨fun i => a.val i ⋄₉ b.val i, by rw [a.spec, b.spec, S.prod]⟩

end Shape

/-- A coordinate representation strictly respecting tensor on objects. -/
structure Mirror (u : Ultrafilter I) (Gs : I → SG) (G : SG) where
  S : Shape Gs G
  Mark {x y} (a : S.Cursor x) (b : S.Cursor y) (f : GA x y) (i : I) : GA (a.val i) (b.val i) → Prop
  live {x y} (a : S.Cursor x) (b : S.Cursor y) (f : GA x y) :
    ∀ᶠ i in u, ∃! g, Mark a b f i g
  id {x} (a : S.Cursor x) :
    ∀ᶠ i in u, Mark a a (.id _) i (.id _)
  seq {x y z} (a : S.Cursor x) (b : S.Cursor y) (c : S.Cursor z) (f : GA x y) (g : GA y z) :
    ∀ᶠ i in u, ∀ h, Mark a b f i h → ∀ k, Mark b c g i k →
      Mark a c (f ≫₉ g) i (h ≫₉ k)
  tensor {x y z w} (a : S.Cursor x) (b : S.Cursor y) (c : S.Cursor z) (d : S.Cursor w)
      (f : GA x y) (g : GA z w) :
    ∀ᶠ i in u, ∀ h, Mark a b f i h → ∀ k, Mark c d g i k →
      Mark (a.prod c) (b.prod d) (f ⊗₉ g) i (h ⊗₉ k)
  assoc {x y z} (a : S.Cursor x) (b : S.Cursor y) (c : S.Cursor z) :
    ∀ᶠ i in u, Mark ((a.prod b).prod c) (a.prod (b.prod c))
      (.assoc x y z) i (.assoc (a.val i) (b.val i) (c.val i))
  braid {x y} (a : S.Cursor x) (b : S.Cursor y) :
    ∀ᶠ i in u, Mark (a.prod b) (b.prod a) (.braid x y) i (.braid (a.val i) (b.val i))
  lUnit {x} (a : S.Cursor x) :
    ∀ᶠ i in u, Mark (S.empty.prod a) a (.lUnit x) i (.lUnit (a.val i))
  rUnit {x} (a : S.Cursor x) :
    ∀ᶠ i in u, Mark (a.prod S.empty) a (.rUnit x) i (.rUnit (a.val i))

section Fixed

abbrev fixedShape (I : Type) (G : SG) : Shape (fun _ : I => G) G where
  proj x _ := x
  unit := rfl
  prod _ _ := rfl

abbrev Mirror.fixed (u : Ultrafilter I) (G : SG) : Mirror u (fun _ => G) G where
  S := fixedShape I G
  Mark a b f i g := g = (show GA (a.val i) (b.val i) from a.spec.symm ▸ b.spec.symm ▸ f)
  live _ _ _ := .of_forall fun _ => existsUnique_eq
  id a := by rw [a.eq_base]; exact .of_forall fun _ => rfl
  seq a b c f g := by
    rw [a.eq_base, b.eq_base, c.eq_base]
    exact .of_forall fun _ _ eh _ ek => congrArg₂ GA.seq eh ek
  tensor a b c d f g := by
    rw [a.eq_base, b.eq_base, c.eq_base, d.eq_base]
    exact .of_forall fun _ _ eh _ ek => congrArg₂ GA.tensor eh ek
  assoc a b c := by rw [a.eq_base, b.eq_base, c.eq_base]; exact .of_forall fun _ => rfl
  braid a b := by rw [a.eq_base, b.eq_base]; exact .of_forall fun _ => rfl
  lUnit a := by rw [a.eq_base]; exact .of_forall fun _ => rfl
  rUnit a := by rw [a.eq_base]; exact .of_forall fun _ => rfl

end Fixed
end OAI.NumberTheory.Langlands.SG
