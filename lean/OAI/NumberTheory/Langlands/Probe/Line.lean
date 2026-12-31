module

public import OAI.NumberTheory.Langlands.Probe.Monom
public import OAI.NumberTheory.Langlands.QFree

/-!
# The ℚ-linear category of lines on a projective probe

This is the category of all integral (or rational) twists. Arrows are
finite linear combinations of monomials of the appropriate multidegree.
See P4, `Prices on projective probes`. This will be our source category
for coherent diagrams (with cube acyclicity conditions imposed later).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open CategoryTheory

variable {ι : Type}

/-- Pre-linearization monomial category. -/
@[ext]
structure MonoLine (G : Type) (d : ι → ℕ) where
  level : ι → G

abbrev Line (G : Type) (d : ι → ℕ) := QFree (MonoLine G d)

variable {G : Type} {d : ι → ℕ}

def bundle (d : ι → ℕ) (x : ι → G) : Line G d := ⟨⟨x⟩⟩
def Line.level (x : Line G d) : ι → G := x.obj.level

@[simp]
theorem Line.level_bundle (x : ι → G) : (bundle d x).level = x := rfl

@[simp]
theorem Line.bundle_level (x : Line G d) : bundle d x.level = x := rfl

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {x y z : ι → G}

instance : SmallCategory (MonoLine G d) where
  Hom x y := Monom d x.level y.level
  id _ := Monom.id d _
  comp := Monom.comp
  id_comp := Monom.id_comp
  comp_id := Monom.comp_id
  assoc := Monom.assoc

def Monom.edge (m : Monom d x y) : bundle d x ⟶ bundle d y := QFree.gen m

@[simp]
theorem Monom.edge_id (x : ι → G) : (Monom.id d x).edge = 𝟙 (bundle d x) := rfl

theorem Monom.edge_comp (m : Monom d x y) (n : Monom d y z) :
    (m.comp n).edge = m.edge ≫ n.edge :=
  QFree.gen_comp (x := bundle d x) (z := bundle d z) (y := bundle d y) m n

namespace Line

/-- Induction principle for arrows of `Line`. -/
@[elab_as_elim]
theorem induction {motive : (bundle d x ⟶ bundle d y) → Prop} (f)
    (zero : motive 0)
    (add : ∀ f g, motive f → motive g → motive (f + g))
    (smul : ∀ (r : ℚ) f, motive f → motive (r • f))
    (edge : ∀ m : Monom d x y, motive m.edge) : motive f :=
  QFree.induction f zero add smul edge

def coeff : (bundle d x ⟶ bundle d y) ≃ₗ[ℚ] (Monom d x y →₀ ℚ) := QFree.coeff

@[simp] theorem coeff_edge (m : Monom d x y) :
    coeff m.edge = Finsupp.single m 1 := rfl

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  (d : ι → ℕ) (obj : (ι → G) → C)
  (edge : ∀ {x y}, Monom d x y → (obj x ⟶ obj y))
  (id : ∀ x, edge (Monom.id d x) = 𝟙 (obj x))
  (comp : ∀ {x y z} (m : Monom d x y) (n : Monom d y z),
    edge (m.comp n) = edge m ≫ edge n)

include id comp

/-- Extend monomial data linearly. -/
def lift : Line G d ⥤ C := QFree.lift {
  obj l := obj l.level
  map m := edge m
  map_id l := id l.level
  map_comp := comp }

instance : (lift d obj edge id comp).Additive := by unfold lift; infer_instance

instance : (lift d obj edge id comp).Linear ℚ := by unfold lift; infer_instance

theorem lift_obj (x : ι → G) : (lift d obj edge id comp).obj (bundle d x) = obj x := rfl

@[simp]
theorem lift_map_edge (m : Monom d x y) :
    (lift d obj edge id comp).map m.edge = edge m := by
  unfold lift Monom.edge
  erw [QFree.lift_gen]
  rfl

end Line
end OAI.NumberTheory.Langlands.Probe
