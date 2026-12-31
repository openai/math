module

public import OAI.NumberTheory.Langlands.WD.WDArtinDefs
public import OAI.NumberTheory.Langlands.WD.Class
import OAI.NumberTheory.Langlands.WD.ClassUnram
import OAI.NumberTheory.Langlands.WDEulerOps
import OAI.NumberTheory.Langlands.FRep.SwanOps
import OAI.NumberTheory.Langlands.FRep.SwanTensor

/-!
# Artin conductor of a Weil–Deligne pair
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree UpperRam

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
  (D E : WD k W)

theorem Iso.artin {D E : WD k W} (e : D.Iso E) : D.artin = E.artin := by
  rw [WD.artin, WD.artin, e.r.dim, e.eulerPart.dim, e.r.swan]

theorem swan_le_artin : D.r.swan ≤ D.artin :=
  le_add_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast D.dim_eulerPart_le))

theorem artin_nonneg : 0 ≤ D.artin := D.r.swan_nonneg.trans D.swan_le_artin

theorem Unramified.swan {D : WD k W} (h : D.Unramified) : D.r.swan = 0 :=
  FRep.swan_eq_zero fun r _ => (ram_le W r).trans h.2

theorem Unramified.artin {D : WD k W} (h : D.Unramified) : D.artin = 0 := by
  rw [WD.artin, h.eulerPart.dim, h.swan, sub_self, add_zero]

theorem one_le_artin (h : ¬ D.Unramified) : 1 ≤ D.artin := by
  have hh : D.eulerPart.dim < D.r.dim :=
    D.dim_eulerPart_le.lt_of_ne (mt D.unramified_iff.mpr h)
  refine le_add_of_le_of_nonneg (le_sub_iff_add_le'.mpr ?_) D.r.swan_nonneg
  exact_mod_cast hh

@[simp] theorem artin_eq_zero : D.artin = 0 ↔ D.Unramified :=
  ⟨fun h => by_contradiction fun hn => zero_lt_one.not_ge ((D.one_le_artin hn).trans h.le),
   Unramified.artin⟩

@[simp] theorem artin_zero : (0 : WD k W).artin = 0 := unramified_zero.artin

@[simp] theorem artin_one : (1 : WD k W).artin = 0 := unramified_one.artin

@[simp] theorem artin_dual : D.dual.artin = D.artin := by
  rw [artin, artin, dim_eulerPart_dual, r_dual, FRep.dim_dual,
    D.r.swan_dual (fun r => D.openKer.semisimple_comp_compact _ (compact_ram W r))]

@[simp] theorem artin_prod : (D.prod E).artin = D.artin + E.artin := by
  rw [artin, artin, artin, (D.eulerPart_prod E).dim, r_prod,
    FRep.dim_prod, FRep.dim_prod, Nat.cast_add, Nat.cast_add,
    FRep.swan_prod D.openKer.ramFinite E.openKer.ramFinite]
  abel

theorem Unramified.artin_tensor {D : WD k W} (h : D.Unramified) :
    (D.tensor E).artin = D.r.dim * E.artin := by
  have h₁ := D.r.swan_tensor_le D.openKer.ramFinite E.openKer.ramFinite
  have h₂ := D.r.le_swan_tensor D.openKer.ramFinite E.openKer.ramFinite
  rw [h.swan, mul_zero, add_zero] at h₁ h₂
  rw [WD.artin, WD.artin, (h.eulerPart_tensor E).dim, r_tensor, h₁.antisymm h₂,
    FRep.dim_tensor, FRep.dim_tensor, Nat.cast_mul, Nat.cast_mul, mul_add, mul_sub]

@[simp] theorem artin_unram (a : kˣ) : (D.unram a).artin = D.artin := by
  rw [artin, artin, dim_eulerPart_unram, r_unram, FRep.dim_unram,
    FRep.unram, FRep.swan_twist]
  intro g (hg : deg g = 0)
  simp [hg]

@[simp] theorem artin_tate (b : ℤ) : (D.tate b).artin = D.artin :=
  D.artin_unram _

theorem artin_comp {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
    [UpperRam W'] (f : W' →* W) (hf : Compatible f)
    (hr : ∀ r, (ram r).map f = ram r) :
    (D.comp f hf).artin = D.artin := by
  have hi : (inertia W').map f = inertia W := by simpa using hr 0
  rw [artin, artin, (D.eulerPart_comp f hf hi).dim, r_comp, D.r.swan_comp f hr]
  rfl

namespace Class

variable (x y : Class k W)

@[simp] theorem artin_cl : D.cl.artin = D.artin := D.out_cl.artin

theorem artin_nonneg : 0 ≤ x.artin := x.out.artin_nonneg

@[simp] theorem artin_eq_zero : x.artin = 0 ↔ x.Unramified :=
  x.out.artin_eq_zero

@[simp] theorem artin_zero : (0 : Class k W).artin = 0 := by
  rw [← cl_zero, artin_cl, WD.artin_zero]

@[simp] theorem artin_one : (1 : Class k W).artin = 0 := by
  rw [← cl_one, artin_cl, WD.artin_one]

@[simp] theorem artin_dual : x.dual.artin = x.artin := by
  cases x
  rw [← cl_dual, artin_cl, artin_cl, WD.artin_dual]

@[simp] theorem artin_unram (a : kˣ) : (x.unram a).artin = x.artin := by
  cases x
  rw [← cl_unram, artin_cl, artin_cl, WD.artin_unram]

@[simp] theorem artin_tate (b : ℤ) : (x.tate b).artin = x.artin := x.artin_unram _

@[simp] theorem artin_add : (x + y).artin = x.artin + y.artin := by
  cases x; cases y
  rw [← cl_prod, artin_cl, artin_cl, artin_cl, artin_prod]

/-- The additive map for `artin`. -/
def artinHom : Class k W →+ ℝ where
  toFun x := x.artin
  map_zero' := artin_zero ..
  map_add' _ _ := artin_add ..

@[simp] theorem artinHom_apply (x : Class k W) : artinHom x = x.artin := rfl

@[simp] theorem artin_sum {ι : Type*} (s : Finset ι) (p : ι → Class k W) :
    (∑ i ∈ s, p i).artin = ∑ i ∈ s, (p i).artin :=
  map_sum artinHom p s

@[simp] theorem artin_multiset_sum (s : Multiset (Class k W)) :
    s.sum.artin = (s.map (·.artin)).sum :=
  map_multiset_sum artinHom s

@[simp] theorem artin_nsmul (n : ℕ) (x : Class k W) :
    (n • x).artin = n * x.artin :=
  by simpa using map_nsmul artinHom n x

end Class

@[simp] theorem artin_pi {ι : Type} [Fintype ι] (p : ι → WD k W) :
    (pi p).artin = ∑ i, (p i).artin := by
  rw [← Class.artin_cl, cl_pi, Class.artin_sum]
  simp only [Class.artin_cl]

end OAI.NumberTheory.Langlands.WD
