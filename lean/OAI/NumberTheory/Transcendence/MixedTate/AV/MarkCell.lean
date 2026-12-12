module

public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops

/-!
# A scheme marked by finitely many sections

Use the cell of a pair given by the marking map, whose domain is the
coproduct of copies of the base. This allows marks that are not disjoint,
and even repeated markers.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.SFT

universe u

variable {S T : Scheme.{u}} {X Y Z : SFT S} {X' : SFT T}
variable {ι κ μ : Type u} [Finite ι] [Finite κ] [Finite μ]

/-- Copies of the base for markers. -/
@[implicit_reducible]
def markObj (S : Scheme.{u}) (ι : Type u) [Finite ι] : SFT S :=
  ∐ fun _ : ι => base S

def markIn (S : Scheme.{u}) (i : ι) : base S ⟶ markObj S ι :=
  Sigma.ι (fun _ => base S) i

lemma mark_ext {f g : markObj S ι ⟶ X}
    (h : ∀ i, markIn S i ≫ f = markIn S i ≫ g) : f = g :=
  Sigma.hom_ext f g h

def markMap (x : ι → (base S ⟶ X)) : markObj S ι ⟶ X :=
  Sigma.desc x

@[reassoc (attr := simp)] lemma markIn_markMap (x : ι → (base S ⟶ X)) (i : ι) :
    markIn S i ≫ markMap x = x i := Sigma.ι_comp_desc x i

lemma markMap_comp (x : ι → (base S ⟶ X)) (f : X ⟶ Y) :
    markMap x ≫ f = markMap (fun i => x i ≫ f) := by
  apply mark_ext; simp

def markReindex (S : Scheme.{u}) (r : ι → κ) : markObj S ι ⟶ markObj S κ :=
  markMap (fun i => markIn S (r i))

@[reassoc (attr := simp)] lemma markIn_reindex (S : Scheme.{u}) (r : ι → κ) (i : ι) :
    markIn S i ≫ markReindex S r = markIn S (r i) :=
  markIn_markMap _ _

@[simp] lemma markReindex_id :
    markReindex S (id : ι → ι) = 𝟙 _ := by
  apply mark_ext; simp

lemma markReindex_comp (r : ι → κ) (r' : κ → μ) :
    markReindex S (r' ∘ r) = markReindex S r ≫ markReindex S r' := by
  apply mark_ext; simp

@[simps] def markReindexIso (S : Scheme.{u}) (e : ι ≃ κ) : markObj S ι ≅ markObj S κ where
  hom := markReindex S e
  inv := markReindex S e.symm
  hom_inv_id := by apply mark_ext; simp
  inv_hom_id := by apply mark_ext; simp

instance (e : ι ≃ κ) : IsIso (markReindex S e) :=
  (markReindexIso S e).isIso_hom

@[reassoc] lemma reindex_markMap (x : κ → (base S ⟶ X)) (r : ι → κ) :
    markReindex S r ≫ markMap x = markMap (fun i => x (r i)) := by
  apply mark_ext; simp

variable {x : ι → (base S ⟶ X)} {y : κ → (base S ⟶ Y)} {z : μ → (base S ⟶ Z)}

lemma markMap_square (f : X ⟶ Y) (r : ι → κ) (h : ∀ i, x i ≫ f = y (r i)) :
    markReindex S r ≫ markMap y = markMap x ≫ f := by
  apply mark_ext; simp [h]

/-- The cell of a scheme relative to a marking. -/
abbrev markCell (X : SFT S) (x : ι → (base S ⟶ X)) : Cell (SFT S) :=
  Cell.pair (markMap x)

abbrev markCellMap (f : X ⟶ Y) (r : ι → κ) (h : ∀ i, x i ≫ f = y (r i)) :
    X.markCell x ⟶ Y.markCell y :=
  Cell.pairMap _ _ (markReindex S r) f (markMap_square _ _ h)

@[simp] lemma markCellMap_id (x : ι → (base S ⟶ X)) :
    markCellMap (x := x) (y := x) (𝟙 X) id (by simp) = 𝟙 _ := by
  unfold markCellMap Cell.pairMap; simp

lemma markCellMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (r : ι → κ) (s : κ → μ)
    (h : ∀ i, x i ≫ f = y (r i)) (k : ∀ j, y j ≫ g = z (s j)) :
    markCellMap f r h ≫ markCellMap g s k =
      markCellMap (f ≫ g) (s ∘ r) (by simp [← Category.assoc, h, k]) := by
  unfold markCellMap Cell.pairMap
  simp [Cell.coneMap_comp, markReindex_comp]

instance (f : X ⟶ Y) [IsIso f] (e : ι ≃ κ) (h : ∀ i, x i ≫ f = y (e i)) :
    IsIso (markCellMap f e h) := by
  unfold markCellMap Cell.pairMap
  infer_instance

end AlgebraicGeometry.SFT
