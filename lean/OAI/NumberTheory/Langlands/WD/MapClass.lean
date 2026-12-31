module

public import OAI.NumberTheory.Langlands.WD.Class.MapClassDefs
public import OAI.NumberTheory.Langlands.WD.Class
import OAI.NumberTheory.Langlands.WD.ClassUnram
import OAI.NumberTheory.Langlands.WD.MapReflection
import OAI.NumberTheory.Langlands.WD.MapOps
import OAI.NumberTheory.Langlands.MapWeil
import OAI.NumberTheory.Langlands.FRep.ScalarClass

/-!
# Scalar extension on isomorphism classes

On classes, `map` and `baseChange` are interchangeable (when mapping by
the designated algebra map), using `Class.map_algebraMap`. Most lemmas
are provided only for `map`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

variable {k l m : Type} {G : Type} [Field k] [Field l] [Field m] [CharZero k]
  [CharZero l] [CharZero m] [Group G] [TopologicalSpace G] [WeilDegree G]
  (X : WD k G)

variable (σ : k →+* l)

@[simp] theorem cl_map : (X.map σ).cl = X.cl.map σ :=
  (X.out_cl.symm.map σ).cl

variable (l) in
@[simp] theorem cl_baseChange [Algebra k l] : (X.baseChange l).cl = X.cl.baseChange l :=
  (X.out_cl.symm.baseChange l).cl

namespace Class

variable (x y : Class k G)

variable (l) in
theorem map_algebraMap [Algebra k l] :
    x.map (algebraMap k l) = x.baseChange l :=
  congrArg cl (x.out.map_algebraMap l)

@[simp] theorem map_zero_eq : (0 : Class k G).map σ = 0 := by
  rw [← cl_zero, ← cl_map]
  exact (map_zero_iso _).cl

@[simp] theorem map_one_eq : (1 : Class k G).map σ = 1 := by
  rw [← cl_one, ← cl_map]
  exact (map_one_iso _).cl

@[simp] theorem map_add_eq : (x + y).map σ = x.map σ + y.map σ := by
  cases x; cases y; simp only [← cl_prod, ← cl_map]
  exact (map_prod_iso ..).cl

@[simp] theorem map_mul_eq : (x * y).map σ = x.map σ * y.map σ := by
  cases x; cases y; simp only [← cl_tensor, ← cl_map]
  exact (map_tensor_iso ..).cl

/-- Scalar extension on classes as a semiring homomorphism. -/
def mapRingHom : Class k G →+* Class l G where
  toFun x := x.map σ
  map_zero' := map_zero_eq σ
  map_one' := map_one_eq σ
  map_add' := map_add_eq σ
  map_mul' := map_mul_eq σ

@[simp] theorem mapRingHom_apply : mapRingHom σ x = x.map σ := rfl

@[simp] theorem map_sum_eq {ι : Type*} (s : Finset ι) (x : ι → Class k G) :
    (∑ i ∈ s, x i).map σ = ∑ i ∈ s, (x i).map σ :=
  map_sum (mapRingHom σ) x s

@[simp] theorem map_nsmul_eq (n : ℕ) : (n • x).map σ = n • x.map σ :=
  map_nsmul (mapRingHom σ) _ _

@[simp] theorem map_pow_eq (n : ℕ) : (x ^ n).map σ = (x.map σ) ^ n :=
  map_pow (mapRingHom σ) _ _

theorem map_dual : x.dual.map σ = (x.map σ).dual := by
  cases x; simp only [← cl_dual, ← cl_map]
  exact (map_dual_iso ..).cl

theorem map_comp {H : Type} [Group H] [TopologicalSpace H] [WeilDegree H]
    (f : H →* G) (hf : WeilDegree.Compatible f) :
    (x.comp f hf).map σ = (x.map σ).comp f hf := by
  cases x; simp only [← cl_comp, ← cl_map, WD.map_comp]

@[simp] theorem map_id : x.map (RingHom.id _) = x := by
  cases x; rw [← cl_map]
  exact (WD.map_id _).cl

theorem map_map (τ : l →+* m) : (x.map σ).map τ = x.map (τ.comp σ) := by
  cases x; simp only [← cl_map]
  exact (WD.map_map ..).cl

@[simp] theorem r_map : (x.map σ).r = x.r.map σ := by
  cases x; rw [← cl_map, r_cl, r_cl, WD.r_map, FRep.cl_map]

theorem map_unram (a : kˣ) :
    (x.unram a).map σ = (x.map σ).unram (Units.map σ.toMonoidHom a) := by
  cases x; simp only [← cl_unram, ← cl_map, WD.map_unram]

theorem map_tate (b : ℤ) :
    (x.tate b).map σ = (x.map σ).tate b := by
  cases x; simp only [← cl_tate, ← cl_map, WD.map_tate]

theorem injective_map :
    Function.Injective (fun x : Class k G => x.map σ) := by
  intro x y
  cases x; cases y
  simp only [← cl_map, cl_eq_iff, iso_map_iff, imp_self]

@[simp] theorem map_inj : x.map σ = y.map σ ↔ x = y :=
  (injective_map σ).eq_iff

end Class
end OAI.NumberTheory.Langlands.WD
