module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.WD.WDEulerDefs
public import OAI.NumberTheory.Langlands.WD.Class
import OAI.NumberTheory.Langlands.WD.EndOp
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Euler polynomial of a Weil–Deligne pair
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W] (D E : WD k W)

theorem inertia_le_ker_eulerPart : inertia W ≤ D.eulerPart.ρ.ker :=
  D.ker.le_ker_fixed _

theorem Iso.eulerPart {D E : WD k W} (h : D.Iso E) :
    D.eulerPart.Iso E.eulerPart :=
  h.ker.fixed _

theorem eulerPart_of_N_eq_zero (h : D.N = 0) :
    D.eulerPart.Iso (D.r.fixed (inertia W)) :=
  (D.ker_of_N_eq_zero h).fixed _

theorem Unramified.eulerPart {D : WD k W} (h : D.Unramified) :
    D.eulerPart.Iso D.r :=
  (D.eulerPart_of_N_eq_zero h.1).trans (D.r.fixed_iso_of_le _ h.2)

theorem dim_eulerPart_le_ker : D.eulerPart.dim ≤ D.ker.dim :=
  D.ker.fixedDim_le _

theorem dim_ker_le : D.ker.dim ≤ D.r.dim :=
  Submodule.finrank_le (LinearMap.ker D.N)

theorem dim_eulerPart_le : D.eulerPart.dim ≤ D.r.dim :=
  D.dim_eulerPart_le_ker.trans D.dim_ker_le

theorem unramified_iff : D.Unramified ↔ D.eulerPart.dim = D.r.dim := by
  refine ⟨fun h => h.eulerPart.dim, fun h => ?_⟩
  have h0 : D.N = 0 := D.dim_ker_eq.mp (D.dim_ker_le.antisymm
    (h.ge.trans D.dim_eulerPart_le_ker))
  rw [(D.eulerPart_of_N_eq_zero h0).dim, FRep.dim_fixed, FRep.fixedDim_eq_dim] at h
  exact ⟨h0, h⟩

theorem Iso.unramified_iff {D E : WD k W} (h : D.Iso E) :
    D.Unramified ↔ E.Unramified := by
  rw [WD.unramified_iff, WD.unramified_iff, h.eulerPart.dim, h.r.dim]

@[simp] theorem unramified_zero : (0 : WD k W).Unramified := by
  rw [unramified_iff]
  exact (dim_eulerPart_le _).antisymm (by simp)

@[simp] theorem unramified_one : (1 : WD k W).Unramified :=
  ⟨rfl, fun _ _ => rfl⟩

theorem eulerPart_prod :
    (D.prod E).eulerPart.Iso (D.eulerPart.prod E.eulerPart) :=
  ((D.ker_prod E).fixed _).trans (FRep.fixed_prod ..)

@[simp] theorem unramified_prod :
    (D.prod E).Unramified ↔ D.Unramified ∧ E.Unramified := by
  rw [unramified_iff, unramified_iff, unramified_iff,
    (D.eulerPart_prod E).dim, r_prod, FRep.dim_prod, FRep.dim_prod]
  have := D.dim_eulerPart_le
  have := E.dim_eulerPart_le
  omega

@[simp] theorem unramified_pi {ι : Type} [Finite ι] (p : ι → WD k W) :
    (pi p).Unramified ↔ ∀ i, (p i).Unramified :=
  pi_iff _ _ Iso.unramified_iff unramified_zero unramified_prod

@[simp] theorem natDegree_euler : D.euler.natDegree = D.eulerPart.dim :=
  D.eulerPart.natDegree_euler _

@[simp] theorem coeff_euler_zero : D.euler.coeff 0 = 1 :=
  D.eulerPart.coeff_euler_zero _

@[simp] theorem euler_ne_zero : D.euler ≠ 0 := by
  intro h
  have := D.coeff_euler_zero
  rw [h, Polynomial.coeff_zero] at this
  exact zero_ne_one this

theorem eulerRoots_eq : D.eulerRoots = D.euler.reverse.roots := by
  rw [euler, FRep.reverse_euler]
  rfl

@[simp] theorem zero_notMem_eulerRoots : 0 ∉ D.eulerRoots :=
  D.eulerPart.zero_notMem_roots _

theorem unramified_iff_degree : D.Unramified ↔ D.euler.natDegree = D.r.dim := by
  rw [unramified_iff, natDegree_euler]

section

variable [IsAlgClosed k]

theorem euler_eq : D.euler =
    (D.eulerRoots.map (1 - Polynomial.C · * Polynomial.X)).prod :=
  D.eulerPart.euler_eq _

@[simp] theorem card_eulerRoots : D.eulerRoots.card = D.eulerPart.dim :=
  D.eulerPart.card_roots _

theorem unramified_iff_card : D.Unramified ↔ D.eulerRoots.card = D.r.dim := by
  rw [unramified_iff, card_eulerRoots]

theorem euler_eq_iff : D.euler = E.euler ↔ D.eulerRoots = E.eulerRoots := by
  constructor <;> intro h
  · rw [eulerRoots_eq, eulerRoots_eq, h]
  · rw [euler_eq, euler_eq, h]

end

theorem Iso.eulerRoots {D E : WD k W} (h : D.Iso E) : D.eulerRoots = E.eulerRoots :=
  congr_fun h.eulerPart.roots _

theorem Unramified.eulerRoots {D : WD k W} (h : D.Unramified) :
    D.eulerRoots = D.r.roots (frob W)⁻¹ :=
  congr_fun h.eulerPart.roots _

@[simp] theorem eulerRoots_zero : (0 : WD k W).eulerRoots = 0 := by
  rw [unramified_zero.eulerRoots, r_zero]
  simp

@[simp] theorem eulerRoots_prod : (D.prod E).eulerRoots = D.eulerRoots + E.eulerRoots := by
  rw [eulerRoots, (D.eulerPart_prod E).roots, FRep.roots_prod]
  rfl

theorem Iso.euler {D E : WD k W} (h : D.Iso E) : D.euler = E.euler :=
  congr_fun h.eulerPart.euler _

theorem Unramified.euler {D : WD k W} (h : D.Unramified) :
    D.euler = D.r.euler (frob W)⁻¹ :=
  congr_fun h.eulerPart.euler _

@[simp] theorem euler_zero : (0 : WD k W).euler = 1 := by
  rw [unramified_zero.euler, r_zero]
  simp

@[simp] theorem euler_prod : (D.prod E).euler = D.euler * E.euler := by
  rw [euler, (D.eulerPart_prod E).euler, FRep.euler_prod]
  rfl

@[simp] theorem eulerRoots_one : (1 : WD k W).eulerRoots = {1} := by
  rw [unramified_one.eulerRoots, r_one, FRep.roots_one]

@[simp] theorem euler_one : (1 : WD k W).euler = 1 - Polynomial.X := by
  have hs : ((1 : FRep k W).charpoly (frob W)⁻¹).Splits := by
    rw [FRep.charpoly_one]
    simpa using Polynomial.Splits.X_sub_C (1 : k)
  rw [unramified_one.euler, r_one, FRep.euler_eq_of_splits _ _ hs]
  simp

theorem ρ_eulerPart_eq {a b : W} (h : deg a = deg b) :
    D.eulerPart.ρ a = D.eulerPart.ρ b := by
  have hk : a / b ∈ inertia W := by
    change deg (a / b) = 0
    simp [div_eq_mul_inv, h]
  calc
    D.eulerPart.ρ a = D.eulerPart.ρ (a / b * b) := by rw [div_mul_cancel]
    _ = _ := by
      have hn : D.eulerPart.ρ (a / b) = 1 := D.inertia_le_ker_eulerPart hk
      rw [map_mul, hn, one_mul]

theorem euler_of_deg {g : W} (hg : deg g = -1) : D.euler = D.eulerPart.euler g := by
  unfold euler FRep.euler FRep.charpoly
  rw [D.ρ_eulerPart_eq (b := g) (by simp [hg])]

theorem eulerRoots_of_deg {g : W} (hg : deg g = -1) :
    D.eulerRoots = D.eulerPart.roots g := by
  rw [eulerRoots_eq, D.euler_of_deg hg, FRep.reverse_euler]
  rfl

namespace Class

variable (x y : Class k W)

@[simp] theorem unramified_cl : D.cl.Unramified ↔ D.Unramified := D.out_cl.unramified_iff

@[simp] theorem eulerPart_cl : D.cl.eulerPart = D.eulerPart.cl := D.out_cl.eulerPart.cl

@[simp] theorem eulerRoots_cl : D.cl.eulerRoots = D.eulerRoots := D.out_cl.eulerRoots

@[simp] theorem euler_cl : D.cl.euler = D.euler := D.out_cl.euler

theorem unramified_iff : x.Unramified ↔ x.eulerPart.dim = x.r.dim := by
  cases x; simp [WD.unramified_iff]

@[simp] theorem unramified_zero : (0 : Class k W).Unramified := by
  rw [← cl_zero, unramified_cl]
  exact WD.unramified_zero

@[simp] theorem unramified_one : (1 : Class k W).Unramified := by
  rw [← cl_one, unramified_cl]
  exact WD.unramified_one

@[simp] theorem unramified_add : (x + y).Unramified ↔ x.Unramified ∧ y.Unramified := by
  cases x; cases y; rw [← cl_prod]; simp only [unramified_cl, unramified_prod]

@[simp] theorem eulerPart_zero : (0 : Class k W).eulerPart = 0 := by
  rw [← cl_zero, eulerPart_cl]
  exact WD.unramified_zero.eulerPart.cl

@[simp] theorem eulerPart_one : (1 : Class k W).eulerPart = 1 := by
  rw [← cl_one, eulerPart_cl]
  exact WD.unramified_one.eulerPart.cl

@[simp] theorem eulerPart_add : (x + y).eulerPart = x.eulerPart + y.eulerPart := by
  cases x; cases y
  rw [← cl_prod, eulerPart_cl, eulerPart_cl, eulerPart_cl, ← FRep.cl_prod]
  exact (eulerPart_prod ..).cl

/-- The additive map for `eulerPart`. -/
def eulerPartHom : Class k W →+ FRep.Class k W where
  toFun x := x.eulerPart
  map_zero' := eulerPart_zero ..
  map_add' _ _ := eulerPart_add ..

@[simp] theorem eulerPartHom_apply (x : Class k W) : eulerPartHom x = x.eulerPart := rfl

@[simp] theorem eulerPart_sum {ι : Type*} (s : Finset ι) (p : ι → Class k W) :
    (∑ i ∈ s, p i).eulerPart = ∑ i ∈ s, (p i).eulerPart :=
  map_sum eulerPartHom p s

@[simp] theorem eulerPart_multiset_sum (s : Multiset (Class k W)) :
    s.sum.eulerPart = (s.map (·.eulerPart)).sum :=
  map_multiset_sum eulerPartHom s

@[simp] theorem eulerPart_nsmul (n : ℕ) (x : Class k W) :
    (n • x).eulerPart = n • x.eulerPart :=
  map_nsmul eulerPartHom n x

@[simp] theorem eulerRoots_zero : (0 : Class k W).eulerRoots = 0 := by
  rw [← cl_zero, eulerRoots_cl, WD.eulerRoots_zero]

@[simp] theorem eulerRoots_one : (1 : Class k W).eulerRoots = {1} := by
  rw [← cl_one, eulerRoots_cl, WD.eulerRoots_one]

@[simp] theorem eulerRoots_add : (x + y).eulerRoots = x.eulerRoots + y.eulerRoots := by
  cases x; cases y
  rw [← cl_prod, eulerRoots_cl, eulerRoots_cl, eulerRoots_cl, eulerRoots_prod]

/-- The additive map for `eulerRoots`. -/
def eulerRootsHom : Class k W →+ Multiset k where
  toFun x := x.eulerRoots
  map_zero' := eulerRoots_zero ..
  map_add' _ _ := eulerRoots_add ..

@[simp] theorem eulerRootsHom_apply (x : Class k W) : eulerRootsHom x = x.eulerRoots := rfl

@[simp] theorem eulerRoots_sum {ι : Type*} (s : Finset ι) (p : ι → Class k W) :
    (∑ i ∈ s, p i).eulerRoots = ∑ i ∈ s, (p i).eulerRoots :=
  map_sum eulerRootsHom p s

@[simp] theorem eulerRoots_multiset_sum (s : Multiset (Class k W)) :
    s.sum.eulerRoots = (s.map (·.eulerRoots)).sum :=
  map_multiset_sum eulerRootsHom s

@[simp] theorem eulerRoots_nsmul (n : ℕ) (x : Class k W) :
    (n • x).eulerRoots = n • x.eulerRoots :=
  map_nsmul eulerRootsHom n x

@[simp] theorem euler_zero : (0 : Class k W).euler = 1 := by
  rw [← cl_zero, euler_cl, WD.euler_zero]

@[simp] theorem euler_one : (1 : Class k W).euler = 1 - Polynomial.X := by
  rw [← cl_one, euler_cl, WD.euler_one]

@[simp] theorem euler_add : (x + y).euler = x.euler * y.euler := by
  cases x; cases y
  rw [← cl_prod, euler_cl, euler_cl, euler_cl, euler_prod]

@[simp] theorem euler_multiset_sum (s : Multiset (Class k W)) :
    s.sum.euler = (s.map (·.euler)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih]

@[simp] theorem euler_sum {ι : Type*} (s : Finset ι) (p : ι → Class k W) :
    (∑ i ∈ s, p i).euler = ∏ i ∈ s, (p i).euler := by
  change (s.val.map p).sum.euler = (s.val.map (fun i => (p i).euler)).prod
  rw [euler_multiset_sum, Multiset.map_map]
  rfl

@[simp] theorem euler_nsmul (n : ℕ) (x : Class k W) :
    (n • x).euler = x.euler ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, euler_add, ih, pow_succ]

@[simp] theorem natDegree_euler : x.euler.natDegree = x.eulerPart.dim := by
  cases x; simp

@[simp] theorem card_eulerRoots [IsAlgClosed k] : x.eulerRoots.card = x.eulerPart.dim := by
  cases x; simp

theorem eulerRoots_eq : x.eulerRoots = x.euler.reverse.roots := x.out.eulerRoots_eq

theorem euler_eq [IsAlgClosed k] :
    x.euler = (x.eulerRoots.map (1 - Polynomial.C · * Polynomial.X)).prod :=
  x.out.euler_eq

theorem euler_eq_iff [IsAlgClosed k] : x.euler = y.euler ↔ x.eulerRoots = y.eulerRoots :=
  x.out.euler_eq_iff y.out

end Class

variable {ι : Type} (p : ι → WD k W)

theorem eulerPart_pi [Finite ι] :
    (pi p).eulerPart.Iso (FRep.pi fun i => (p i).eulerPart) := by
  let := Fintype.ofFinite ι
  rw [← FRep.cl_eq_iff, FRep.cl_pi, ← Class.eulerPart_cl, cl_pi, Class.eulerPart_sum]
  simp only [Class.eulerPart_cl]

@[simp] theorem euler_pi [Fintype ι] : (pi p).euler = ∏ i, (p i).euler := by
  rw [← Class.euler_cl, cl_pi, Class.euler_sum]
  simp only [Class.euler_cl]

@[simp] theorem eulerRoots_pi [Fintype ι] : (pi p).eulerRoots = ∑ i, (p i).eulerRoots := by
  rw [← Class.eulerRoots_cl, cl_pi, Class.eulerRoots_sum]
  simp only [Class.eulerRoots_cl]

end OAI.NumberTheory.Langlands.WD
