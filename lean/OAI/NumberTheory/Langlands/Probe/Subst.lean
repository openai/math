module

public import OAI.NumberTheory.Langlands.Probe.SectCube
public import OAI.NumberTheory.Langlands.Probe.Single

/-!
# Substitute sections for coordinates on one axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Subst
open CategoryTheory Line SectCube

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable {d : ℕ} {e : ι → ℕ} (u : Fin (d+1) → Sect G e)
variable {x y z : Unit → ℤ}

/-- Value of a monomial under section substitution. -/
def value (m : Monom (one d) x y) : Sect G e :=
  ∏ j, u j ^ (m.pow () j).toNat

theorem value_id (x : Unit → ℤ) : value u (Monom.id (one d) x) = 1 := by
  rw [value]
  exact Finset.prod_eq_one fun j _ => pow_zero _

theorem value_comp (m : Monom (one d) x y) (n : Monom (one d) y z) :
    value u (m.comp n) = value u m * value u n := by
  rw [value, value, value, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_add, Monom.comp_pow, Pi.add_apply, Pi.add_apply,
    Int.toNat_add (m.nonneg () j) (n.nonneg () j)]

variable (w : ι → G) (deg : ∀ j, (u j).deg = w)
include deg

theorem value_deg (m : Monom (one d) x y) :
    (value u m).deg = (y () - x ()) • w := by
  rw [value, Sect.deg_prod, ← m.degree, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Sect.deg_pow, deg, ← natCast_zsmul, Int.toNat_of_nonneg (m.nonneg () j)]

variable (v : ι → G)

def arrow (m : Monom (one d) x y) :
    bundle e (v + x () • w) ⟶ bundle e (v + y () • w) :=
  (value u m).map (by simp [value_deg u w deg, sub_smul])

theorem arrow_id (x : Unit → ℤ) : arrow u w deg v (Monom.id (one d) x) = 𝟙 _ :=
  poly_injective (by simp [arrow, value_id])

theorem arrow_comp (m : Monom (one d) x y) (n : Monom (one d) y z) :
    arrow u w deg v (m.comp n) = arrow u w deg v m ≫ arrow u w deg v n :=
  poly_injective (by simp [arrow, value_comp])

def line : Line ℤ (one d) ⥤ Line G e :=
  Line.lift _ _ (arrow u w deg v) (arrow_id u w deg v) (arrow_comp u w deg v)

instance : (line u w deg v).Additive := by unfold line; infer_instance
instance : (line u w deg v).Linear ℚ := by unfold line; infer_instance

theorem line_obj (x : Unit → ℤ) :
    (line u w deg v).obj (bundle (one d) x) = bundle e (v + x () • w) := rfl

theorem line_edge (m : Monom (one d) x y) :
    (line u w deg v).map m.edge = arrow u w deg v m := Line.lift_map_edge ..

variable (x)

omit deg in
theorem value_cube {s t} (h : s ≤ t) :
    value u (Koszul.edge (one d) x () zero_le_one h) = span u s t := by
  rw [value, span]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Koszul.edge_pow_here, Pi.sub_apply]
  have := h j
  cases a : s j <;> cases b : t j <;> simp [Koszul.weight, a, b] at this ⊢
  exact False.elim ((by decide : ¬ true ≤ false) this)

theorem line_cube :
    koszul (one d) x () zero_le_one ⋙ line u w deg v = cube u (v + x () • w) := by
  refine Line.functor_ext (fun t => ?_) (fun s t f => ?_)
  · rw [Functor.comp_obj, koszul_obj, line_obj, cube_obj, SectCube.level,
      ← value_cube u x bot_le, value_deg u w deg]
    have e : Koszul.level (one d) x () 1 ⊥ () = x () := by simp [Koszul.level, Koszul.weight]
    rw [e, sub_smul, add_assoc, add_sub_cancel]
  · erw [Functor.comp_map, koszul_map, line_edge, arrow, Sect.poly_map, poly_cube,
      value_cube]

end OAI.NumberTheory.Langlands.Probe.Subst
