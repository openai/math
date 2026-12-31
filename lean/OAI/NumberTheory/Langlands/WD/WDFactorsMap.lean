module

public import OAI.NumberTheory.Langlands.WD.WDArtinDefs
public import OAI.NumberTheory.Langlands.WD.Class.MapClassDefs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.WD.WDArtin
import OAI.NumberTheory.Langlands.WD.MapFiltration
import OAI.NumberTheory.Langlands.FRep.FixedScalar
import OAI.NumberTheory.Langlands.FRep.SwanOps
import OAI.NumberTheory.Langlands.FRep.RootsMap

/-!
# WD factors under scalar extension
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
    {l : Type} [Field l] [CharZero l] (D : WD k W) (σ : k →+* l)

theorem eulerPart_map : (D.map σ).eulerPart.Iso (D.eulerPart.map σ) :=
  ((D.map_ker σ).symm.fixed _).trans (D.ker.fixed_map _ σ)

@[simp] theorem dim_eulerPart_map : (D.map σ).eulerPart.dim = D.eulerPart.dim := by
  rw [(D.eulerPart_map σ).dim, FRep.dim_map]

@[simp] theorem unramified_map : (D.map σ).Unramified ↔ D.Unramified := by
  rw [unramified_iff, dim_eulerPart_map, r_map, FRep.dim_map, unramified_iff]

@[simp] theorem euler_map : (D.map σ).euler = D.euler.map σ := by
  rw [euler, (D.eulerPart_map σ).euler, FRep.euler_map, euler]

@[simp] theorem eulerRoots_map [IsAlgClosed k] :
    (D.map σ).eulerRoots = D.eulerRoots.map σ := by
  rw [eulerRoots, (D.eulerPart_map σ).roots, FRep.roots_map, eulerRoots]

@[simp] theorem artin_map [UpperRam W] : (D.map σ).artin = D.artin := by
  rw [artin, dim_eulerPart_map, r_map, FRep.dim_map, FRep.swan_map, artin]

section

variable (l) [Algebra k l]

theorem eulerPart_baseChange :
    (D.baseChange l).eulerPart.Iso (D.eulerPart.baseChange l) := by
  rw [← map_algebraMap, ← FRep.map_algebraMap]
  exact D.eulerPart_map _

@[simp] theorem unramified_baseChange :
    (D.baseChange l).Unramified ↔ D.Unramified := by
  rw [← map_algebraMap, unramified_map]

@[simp] theorem euler_baseChange :
    (D.baseChange l).euler = D.euler.map (algebraMap k l) := by
  rw [← map_algebraMap, euler_map]

@[simp] theorem eulerRoots_baseChange [IsAlgClosed k] :
    (D.baseChange l).eulerRoots = D.eulerRoots.map (algebraMap k l) := by
  rw [← map_algebraMap, eulerRoots_map]

@[simp] theorem artin_baseChange [UpperRam W] :
    (D.baseChange l).artin = D.artin := by
  rw [← map_algebraMap, artin_map]

end

namespace Class

variable (x : Class k W)

@[simp] theorem unramified_map :
    (x.map σ).Unramified ↔ x.Unramified := by
  rw [map, unramified_cl]
  exact x.out.unramified_map σ

@[simp] theorem euler_map :
    (x.map σ).euler = x.euler.map σ := by
  rw [map, euler_cl]
  exact x.out.euler_map σ

@[simp] theorem eulerRoots_map [IsAlgClosed k] :
    (x.map σ).eulerRoots = x.eulerRoots.map σ := by
  rw [map, eulerRoots_cl]
  exact x.out.eulerRoots_map σ

@[simp] theorem artin_map [UpperRam W] :
    (x.map σ).artin = x.artin := by
  rw [map, artin_cl]
  exact x.out.artin_map σ

variable (l) [Algebra k l]

@[simp] theorem unramified_baseChange :
    (x.baseChange l).Unramified ↔ x.Unramified := by
  rw [baseChange, unramified_cl]
  exact x.out.unramified_baseChange l

@[simp] theorem euler_baseChange :
    (x.baseChange l).euler = x.euler.map (algebraMap k l) := by
  rw [baseChange, euler_cl]
  exact x.out.euler_baseChange l

@[simp] theorem eulerRoots_baseChange [IsAlgClosed k] :
    (x.baseChange l).eulerRoots = x.eulerRoots.map (algebraMap k l) := by
  rw [baseChange, eulerRoots_cl]
  exact x.out.eulerRoots_baseChange l

@[simp] theorem artin_baseChange [UpperRam W] :
    (x.baseChange l).artin = x.artin := by
  rw [baseChange, artin_cl]
  exact x.out.artin_baseChange l

end Class
end OAI.NumberTheory.Langlands.WD
