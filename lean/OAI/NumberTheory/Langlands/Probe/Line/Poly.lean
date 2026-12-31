module

public import OAI.NumberTheory.Langlands.Probe.Line
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.CategoryTheory.EqToHom

/-!
# Polynomial representation of maps between lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Line
open CategoryTheory

variable {ι G : Type}

abbrev Code (G : Type) (d : ι → ℕ) :=
  AddMonoidAlgebra ℚ ((i : ι) → Fin (d i + 1) → G)

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  {d : ι → ℕ} {x y z : Line G d} {a b : ι → G}

/-- A polynomial remembers the coordinate monomials and coefficients;
in particular it is unaffected by `eqToHom` conjugations. -/
def poly : (x ⟶ y) →ₗ[ℚ] Code G d :=
  QFree.desc fun (m : Monom d x.level y.level) => .single m.pow 1

@[simp]
theorem poly_edge (m : Monom d a b) : poly m.edge = .single m.pow 1 :=
  QFree.desc_gen (x := bundle d a) (y := bundle d b)
    (fun (m : Monom d a b) => (AddMonoidAlgebra.single m.pow 1 : Code G d)) m

theorem poly_coeff (f : bundle d a ⟶ bundle d b) (m : Monom d a b) :
    (poly f).coeff m.pow = coeff f m := by
  classical
  induction f using induction with
  | zero => simp
  | add _ _ ih ih' => simp [ih, ih']
  | smul _ _ ih => simp [ih]
  | edge m' =>
    have h : m'.pow = m.pow ↔ m' = m := ⟨Monom.ext, congrArg _⟩
    simp [Finsupp.single_apply, h]

theorem poly_injective : Function.Injective (poly (x := x) (y := y)) := by
  obtain ⟨⟨a⟩⟩ := x
  obtain ⟨⟨b⟩⟩ := y
  change Function.Injective (poly (x := bundle d a) (y := bundle d b))
  intro f g h
  refine coeff.injective ?_
  ext m
  rw [← poly_coeff, ← poly_coeff, h]

@[simp]
theorem poly_id (x : Line G d) : poly (𝟙 x) = 1 :=
  (poly_edge (Monom.id d x.level)).trans (by rfl)

@[simp] theorem poly_eqToHom (e : x = y) : poly (eqToHom e) = 1 := by subst e; simp

@[simp] theorem poly_comp (f : x ⟶ y) (g : y ⟶ z) :
    poly (f ≫ g) = poly f * poly g := by
  induction f using QFree.induction with
  | zero => simp
  | add _ _ ih ih' => rw [Preadditive.add_comp, map_add, map_add, ih, ih', add_mul]
  | smul _ _ ih => rw [Linear.smul_comp, map_smul, map_smul, ih, smul_mul_assoc]
  | gen m =>
    induction g using QFree.induction with
    | zero => simp
    | add _ _ ih ih' => rw [Preadditive.comp_add, map_add, map_add, ih, ih', mul_add]
    | smul _ _ ih => rw [Linear.comp_smul, map_smul, map_smul, ih, mul_smul_comm]
    | gen n =>
      change Monom d _ _ at m n
      change poly (m.edge ≫ n.edge) = poly m.edge * poly n.edge
      rw [← Monom.edge_comp, poly_edge, poly_edge, poly_edge, AddMonoidAlgebra.single_mul_single,
        mul_one]
      rfl

theorem heq_of_poly_eq {x' y' : Line G d} (f : x ⟶ y) (g : x' ⟶ y') (hx : x = x') (hy : y = y')
    (h : poly f = poly g) : HEq f g := by
  subst hx hy
  exact heq_of_eq (poly_injective h)

theorem functor_ext {C : Type*} [Category* C] {F H : C ⥤ Line G d}
    (ho : ∀ x, F.obj x = H.obj x)
    (hp : ∀ x y (f : x ⟶ y), poly (F.map f) = poly (H.map f)) : F = H :=
  Functor.hext ho fun x y f => heq_of_poly_eq _ _ (ho _) (ho _) (hp x y f)

end OAI.NumberTheory.Langlands.Probe.Line
