module

public import OAI.NumberTheory.Langlands.LocalWeil.Dense
public import OAI.NumberTheory.Langlands.WeilDegree.Degree

/-! Arithmetic Weil degree. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

instance : WeilDegree (LocalWeil K) where
  q := resCard K
  deg w := (degree K w).toAdd
  one_lt_q := one_lt_resCard K
  deg_mul x y := congrArg Multiplicative.toAdd (map_mul (degree K) x y)
  deg_surjective n := by
    obtain ⟨w, h⟩ := surjective_degree K (.ofAdd n)
    exact ⟨w, congrArg Multiplicative.toAdd h⟩
  continuous_deg := (degree K).continuous
  compact_ker :=
    (isProperMap_degree K).isCompact_preimage (K := {1}) isCompact_singleton

theorem q_eq : WeilDegree.q (LocalWeil K) = resCard K := rfl

variable {K}

theorem deg_eq (w : LocalWeil K) : WeilDegree.deg w = (degree K w).toAdd := rfl

theorem mem_inertia (w : LocalWeil K) :
    w ∈ WeilDegree.inertia (LocalWeil K) ↔ toGalois K w ∈ AbsGal.inertia K := by
  rw [WeilDegree.mem_inertia, deg_eq, AbsGal.mem_inertia,
    ← Multiplicative.toAdd.injective.eq_iff, degree_toGalois, toAdd_one, Int.cast_eq_zero]

end OAI.NumberTheory.Langlands.LocalWeil
