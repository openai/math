module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Space

/-!
# A smallness criterion, formulated just on the category of tests

One weakly terminal test C; a Type-small list of pairs of arrows into C;
any two arrows into C identified by imposing these relations (and identifying
arrows from empty-spectrum sources). This lets us reduce structure group for
torsors, even though the site itself can be large.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {C : D.Test}

/-- An edge between arrows into C. -/
structure Edge (C : D.Test) where
  src : D.Test
  left : src ⟶ C
  right : src ⟶ C

/-- An equivalence relation on the representable, identifying all arrows
from empty tests. -/
structure Link (C : D.Test) where
  R {X : D.Test} : (X ⟶ C) → (X ⟶ C) → Prop
  refl {X : D.Test} (a : X ⟶ C) : R a a
  symm {X : D.Test} {a b : X ⟶ C} : R a b → R b a
  trans {X : D.Test} {a b c : X ⟶ C} : R a b → R b c → R a c
  res {X Y : D.Test} (f : Y ⟶ X) {a b : X ⟶ C} : R a b → R (f ≫ a) (f ≫ b)
  empty {X : D.Test} (h : IsEmpty X.base.space) (a b : X ⟶ C) : R a b

def Link.Holds (L : Link C) (e : Edge C) : Prop := L.R e.left e.right

structure Web (D : Display k) where
  C : D.Test
  r (X : D.Test) : X ⟶ C
  I : Type
  edge : I → Edge C
  total (L : Link C) : (∀ i, L.Holds (edge i)) → ∀ {X : D.Test} (a b : X ⟶ C), L.R a b

def HasNet (D : Display k) : Prop := Nonempty (Web D)

/-- It suffices that modulo edges, r is natural: add one edge identifying r C
with the identity. -/
theorem HasNet.mk (r : (X : D.Test) → X ⟶ C)
    {I : Type} (e : I → Edge C)
    (nat : ∀ L : Link C, (∀ i, L.Holds (e i)) →
      ∀ {X Y : D.Test} (f : X ⟶ Y), L.R (r X) (f ≫ r Y)) :
    HasNet D := by
  let d : Edge C := ⟨C, r C, 𝟙 C⟩
  let p (i : Option I) := i.elim d e
  refine ⟨⟨C, r, Option I, p, ?_⟩⟩
  intro L h X a b
  have h₀ : L.R (r C) (𝟙 C) := h none
  have h₁ (f : X ⟶ C) : L.R (r X) f :=
    L.trans (nat L (fun i => h (some i)) f) (by simpa using L.res f h₀)
  exact L.trans (L.symm (h₁ a)) (h₁ b)

variable {E : Display k} (F : DisplayMap D E)

def Edge.map (e : Edge C) : Edge (F.obj C) where
  src := F.obj e.src
  left := F.map e.left
  right := F.map e.right

def Link.pull (L : Link (F.obj C)) : Link C where
  R a b := L.R (F.map a) (F.map b)
  refl _ := L.refl _
  symm h := L.symm h
  trans h h' := L.trans h h'
  res f _ _ h := by rw [F.map_comp, F.map_comp]; exact L.res (F.map f) h
  empty h _ _ := L.empty h _ _

theorem Web.map_total (w : Web D) (L : Link (F.obj w.C))
    (h : ∀ i, L.Holds ((w.edge i).map F)) (a b : X ⟶ w.C) :
    L.R (F.map a) (F.map b) :=
  w.total (L.pull F) h a b

/-- A natural unit transformation is enough; no full adjointness needed. -/
theorem HasNet.map (G : DisplayMap E D)
    (u : (X : E.Test) → X ⟶ F.obj (G.obj X))
    (hu : ∀ {X Y : E.Test} (f : X ⟶ Y), u X ≫ F.map (G.map f) = f ≫ u Y)
    (h : HasNet D) : HasNet E := by
  obtain ⟨w⟩ := h
  refine .mk (fun X => u X ≫ F.map (w.r _)) (fun i => (w.edge i).map F) ?_
  intro L h X Y f
  rw [← Category.assoc f, ← hu, Category.assoc, ← F.map_comp]
  exact L.res _ (w.map_total F L h ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
