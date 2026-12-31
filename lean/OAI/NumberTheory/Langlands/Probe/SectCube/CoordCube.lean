module

public import OAI.NumberTheory.Langlands.Probe.SectCube
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# The cube of coordinate sections is the Koszul cube
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.SectCube
open CategoryTheory Line Cube AddMonoidAlgebra

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Coordinates on a fixed axis, to power `h`. -/
def coord (d : ι → ℕ) (i : ι) {h : G} (hh : 0 ≤ h) (j : Fin (d i + 1)) : Sect G d :=
  .ofHom (Monom.coord d i j h hh 0).edge

variable (d : ι → ℕ) (i : ι) {h : G} (hh : 0 ≤ h)

@[simp] theorem deg_coord (j) : (coord d i hh j).deg = axis i h := by simp [coord]

theorem code_coord (j) :
    (coord d i hh j).code = single (Monom.coord d i j h hh 0).pow 1 := poly_edge _

theorem coord_add {h' : G} (hh' : 0 ≤ h') (j) :
    coord d i (add_nonneg hh hh') j = coord d i hh j * coord d i hh' j := by
  apply Sect.ext
  · simp
  · rw [Sect.code_mul, code_coord, code_coord, code_coord, single_mul_single, one_mul]
    congr 1
    ext k
    obtain rfl | w := eq_or_ne k i
    · simp [Pi.single_add]
    · simp [w]

@[simp] theorem coord_zero (j) : coord d i (le_refl (0 : G)) j = 1 := by
  apply Sect.ext
  · simp
  · rw [code_coord, Sect.code_one]
    change _ = single 0 1
    congr 1
    ext k
    obtain rfl | w := eq_or_ne k i
    · simp
    · simp [w]

theorem coord_span_code (x : ι → G) {s t} (w : s ≤ t) :
    (span (coord d i hh) s t).code = single (Koszul.edge d x i hh w).pow 1 := by
  let v : Fin (d i + 1) → (k : ι) → Fin (d k + 1) → G :=
    fun j => if s j = t j then 0 else (Monom.coord d i j h hh 0).pow
  have term (j) : (if s j = t j then 1 else coord d i hh j).code = single (v j) 1 := by
    dsimp [v]
    split
    · rfl
    · exact code_coord _ _ _ _
  rw [span, Sect.code_prod]
  simp only [term]
  rw [prod_single _ v (fun _ => 1), Finset.prod_const_one]
  congr 1
  ext k j
  rw [Finset.sum_apply, Finset.sum_apply]
  obtain rfl | e := eq_or_ne k i
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
        Koszul.edge_pow_here, Pi.sub_apply]
    · have := w j
      cases a : s j <;> cases b : t j <;> simp [v, a, b, Koszul.weight] at this ⊢
      exact False.elim ((by decide : ¬ true ≤ false) this)
    · intro l _ p
      dsimp [v]
      split <;> simp [Ne.symm p]
  · rw [Koszul.edge_pow_away _ _ _ _ _ e]
    exact Finset.sum_eq_zero fun l _ => by dsimp [v]; split <;> simp [e]

theorem cube_coord (x : ι → G) : cube (coord d i hh) x = koszul d x i hh := by
  refine Line.functor_ext (fun s => ?_) (fun s t f => ?_)
  · rw [cube_obj, koszul_obj]
    congr 1
    rw [level, span, Sect.deg_prod, Koszul.level, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    cases e : s j <;> simp [e, Koszul.weight]
  · erw [poly_cube, koszul_map, poly_edge]
    exact coord_span_code _ _ _ x (fun j => (f j).le)

end OAI.NumberTheory.Langlands.Probe.SectCube
