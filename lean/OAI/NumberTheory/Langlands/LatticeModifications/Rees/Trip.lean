module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Pad

/-!
# The three-variable pad

API for Rees joint positive data. `Trip d e` is a full subcategory
of the product `S × X × Y` on the positive entries. Each row-domain
condition may depend on s in the base S; over fixed s it's a product.
No upward-closure assumed in the definitions.

Typically S = seed category, X, Y = packet categories of testers,
the two row conditions require enough positive width (and payment)
separately in the X,Y directions. Arrows are unrestricted triples.
Given commuting raw packet actions for positive tuples, we will supply
`F : Trip d e ⥤ C` to a coefficient heart (our raw positive data).
Use of the **full** product hom sets means we must give the action
on triples. In raw applications they usually come simultaneously
from one matrix for the triple of multipliers.

For realization from `F`, we will require *separate additivity*,
and wide rows: the positive domain in each of X,Y enlarges along
any nonzero arrow in S (if s has nonzero-arrow s⟶t and x positive
for s, also positive for t). So actions of mixed arrows whose S-part
is nonzero can equivalently be specified by actions on the separate
axes, subject to interchange whenever all corners defined.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open CategoryTheory DG

variable {S X Y : Type} (d : S → X → Prop) (e : S → Y → Prop)

/-- Domain for joint data on the positive triples `s x y`. Nested-Pad
representation: the coordinates are `A.s.s, A.s.x, A.x`, likewise for
arrows. -/
abbrev Trip := Pad (fun (a : Pad d) => e a.s)

variable [SmallCategory S] [SmallCategory X] [SmallCategory Y]


/-- Positivity persists along nonzero seed arrows. -/
def Wide [Preadditive S] : Prop :=
  ∀ ⦃s t : S⦄ (f : s ⟶ t), f ≠ 0 → ∀ x, d s x → d t x

namespace Trip

/-- Swap tester variables. -/
@[instance_reducible]
def swap : Trip d e ⥤ Trip e d where
  obj A := ⟨⟨A.s.s, A.x, A.ok⟩, A.s.x, A.s.ok⟩
  map f := ⟨⟨f.s.s, f.x⟩, f.s.x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma swap_swap : swap d e ⋙ swap e d = 𝟭 _ := rfl

/-- Y-axis. -/
@[instance_reducible]
def rowY (A : Pad d) : FullDom (e A.s) ⥤ Trip d e :=
  Pad.row (fun a : Pad d => e a.s) A

/-- X-axis. -/
@[instance_reducible]
def rowX (A : Pad e) : FullDom (d A.s) ⥤ Trip d e :=
  rowY e d A ⋙ swap e d

/-- Seed axis. -/
@[instance_reducible]
def rowS (x : X) (y : Y) : FullDom (fun s => d s x ∧ e s y) ⥤ Trip d e where
  obj a := ⟨⟨a.val, x, a.ok.1⟩, y, a.ok.2⟩
  map f := ⟨⟨f,𝟙 _⟩,𝟙 _⟩
  map_id _ := rfl
  map_comp _ _ := Pad.Arrow.ext (Pad.Arrow.ext rfl (Category.id_comp _).symm)
    (Category.id_comp _).symm


/-- Specify a functor to trips by its coordinates. -/
@[instance_reducible]
def mkFunctor {I : Type} [SmallCategory I] (s : I ⥤ S) (x : I ⥤ X) (y : I ⥤ Y)
    (hx : ∀ i, d (s.obj i) (x.obj i)) (hy : ∀ i, e (s.obj i) (y.obj i)) :
    I ⥤ Trip d e :=
  Pad.mkFunctor _ (Pad.mkFunctor d s x hx) y hy

/-- Change of variables and domains. -/
@[instance_reducible]
def map {S' X' Y' : Type} [SmallCategory S'] [SmallCategory X'] [SmallCategory Y']
    (d' : S' → X' → Prop) (e' : S' → Y' → Prop)
    (s : S ⥤ S') (x : X ⥤ X') (y : Y ⥤ Y')
    (hx : ∀ i j, d i j → d' (s.obj i) (x.obj j)) (hy : ∀ i k, e i k → e' (s.obj i) (y.obj k)) :
    Trip d e ⥤ Trip d' e' :=
  mkFunctor d' e' (Pad.fst _ ⋙ Pad.fst _ ⋙ s) (Pad.fst _ ⋙ Pad.snd _ ⋙ x)
    (Pad.snd _ ⋙ y) (fun A => hx _ _ A.s.ok) (fun A => hy _ _ A.ok)

variable {C C' : Type} [SmallCategory C] [SmallCategory C'] [Preadditive C] [Preadditive C']
variable [Preadditive S] [Preadditive X] [Preadditive Y] {d e}

/-- Separate additivity of joint data. -/
structure Multi (F : Trip d e ⥤ C) : Prop where
  addS (x y) : (rowS d e x y ⋙ F).Additive
  addX (A) : (rowX d e A ⋙ F).Additive
  addY (A) : (rowY d e A ⋙ F).Additive


variable {F F' : Trip d e ⥤ C}

lemma Multi.of_iso (h : Multi F) (iso : F ≅ F') : Multi F' where
  addS x y := by
    have := h.addS x y
    exact Functor.additive_of_iso (Functor.isoWhiskerLeft _ iso)
  addX A := by
    have := h.addX A
    exact Functor.additive_of_iso (Functor.isoWhiskerLeft _ iso)
  addY A := by
    have := h.addY A
    exact Functor.additive_of_iso (Functor.isoWhiskerLeft _ iso)

lemma Multi.post (h : Multi F) (G : C ⥤ C') [G.Additive] :
    Multi (F ⋙ G) where
  addS x y := by
    have := h.addS x y
    exact inferInstanceAs (((rowS d e x y ⋙ F) ⋙ G).Additive)
  addX A := by
    have := h.addX A
    exact inferInstanceAs (((rowX d e A ⋙ F) ⋙ G).Additive)
  addY A := by
    have := h.addY A
    exact inferInstanceAs (((rowY d e A ⋙ F) ⋙ G).Additive)

lemma Multi.swapped (h : Multi F) : Multi (swap e d ⋙ F) where
  addX := h.addY
  addY := h.addX
  addS y x := by
    let w := FullDom.widen (fun s (p : e s y ∧ d s x) => p.symm)
    have := h.addS x y
    exact inferInstanceAs ((w ⋙ rowS d e x y ⋙ F).Additive)


lemma Multi.zero_of_s (h : Multi F) {A B : Trip d e} (f : A ⟶ B) (hf : f.s.s = 0) :
    F.map f = 0 := by
  let g : A ⟶ A := ⟨⟨0,𝟙 _⟩,𝟙 _⟩
  have := h.addS A.s.x A.x
  have z : F.map g = 0 := (rowS d e A.s.x A.x ⋙ F).map_zero
    (X := ⟨A.s.s,A.s.ok,A.ok⟩) (Y := ⟨A.s.s,A.s.ok,A.ok⟩)
  have eq : g ≫ f = f := by ext <;> simp [g, hf]
  rw [← eq, F.map_comp, z, Limits.zero_comp]

end Trip

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
