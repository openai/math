module

public import OAI.NumberTheory.Langlands.RamificationIndices
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Basic
import OAI.NumberTheory.Langlands.TruncatedValuationCardinality
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The fundamental identity and integral finiteness
-/

public section

namespace OAI.NumberTheory.Langlands

open IsLocalRing

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [Algebra K L] [NormSMulClass K L]

namespace integers

instance : Module.Finite (integers K) (integers L) := by
  let := toNormedAlgebra K L
  have := LocalFld.finiteDimensional K L
  let f := (Module.finBasis K L).equivFun
  obtain ⟨C, hC⟩ := (isCompact L).exists_bound_of_continuousOn
    (f.toLinearMap.continuous_of_finiteDimensional.continuousOn)
  change ∀ x ∈ (integers L : Set L), ‖f x‖ ≤ C at hC
  have D : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨a, ha, h⟩ := NormedField.exists_norm_lt K (one_div_pos.mpr D)
  let g : integers L →ₗ[integers K] (Fin (Module.finrank K L) → integers K) := {
    toFun x i := ⟨a * f x i, by
      rw [mem_integers, norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left
        (((norm_le_pi_norm _ _).trans (hC x x.prop)).trans (le_max_left _ _))
        (norm_nonneg _)) ((lt_div_iff₀ D).mp h).le⟩
    map_add' x y := by
      funext i
      apply Subtype.ext
      change a * f ((x : L) + y) i = _
      rw [map_add, Pi.add_apply, mul_add]
      rfl
    map_smul' c x := by
      funext i
      apply Subtype.ext
      change a * f ((c : K) • (x : L)) i = (c : K) * (a * f x i)
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  }
  refine Module.Finite.of_injective g fun x y e ↦ Subtype.ext (f.injective ?_)
  funext i
  exact mul_left_cancel₀ (norm_pos_iff.mp ha) (congrArg Subtype.val (congrFun e i))

lemma map_maximalIdeal :
    Ideal.map (algebraMap (integers K) (integers L)) (maximalIdeal (integers K)) =
      maximalIdeal (integers L) ^ ramIndex K L := by
  rw [← span_uniformizer, Ideal.map_span, Set.image_singleton]
  exact span_singleton_eq (ord_algebraMap_uniformizer K L)

lemma ramificationIdx'_eq :
    (maximalIdeal (integers K)).ramificationIdx' (maximalIdeal (integers L)) =
      ramIndex K L := by
  apply Ideal.ramificationIdx'_spec
  · exact (map_maximalIdeal K L).le
  · rw [map_maximalIdeal]
    exact (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field _) _).not_ge

open scoped Classical in
/-- The rank of the quotient extension, with the release's zero value unless
the upper ideal contracts to the lower one. -/
noncomputable abbrev quotientInertiaDegree.{u, v} {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    [Algebra R S] (p : Ideal R) (P : Ideal S) : ℕ :=
  if h : P.comap (algebraMap R S) = p then
    letI : Algebra (R ⧸ p) (S ⧸ P) := Ideal.Quotient.algebraQuotientOfLEComap h.ge
    Module.finrank (R ⧸ p) (S ⧸ P)
  else 0

lemma inertiaDeg'_eq :
    quotientInertiaDegree (maximalIdeal (integers K)) (maximalIdeal (integers L)) =
      resDegree K L := by
  have h : (maximalIdeal (integers L)).comap (algebraMap _ _) = maximalIdeal (integers K) :=
    (Ideal.LiesOver.over (p := maximalIdeal (integers K)) (P := maximalIdeal (integers L))).symm
  rw [quotientInertiaDegree, dite_eq_left h, resDegree_eq_finrank]
  rfl

end integers

theorem ramIndex_mul_resDegree :
    ramIndex K L * resDegree K L = Module.finrank K L := by
  let p := maximalIdeal (integers K)
  let q := maximalIdeal (integers L)
  let : Unique (p.primesOver (integers L)) := {
    default := ⟨q, inferInstance, inferInstance⟩
    uniq x := Subtype.ext (eq_maximalIdeal (Ideal.isMaximal_of_mem_primesOver x.prop))
  }
  rw [IsFractionRing.finrank_eq (integers K) K (integers L) L,
    ← Ideal.sum_ramification_inertia_eq_finrank p, Fintype.sum_unique]
  change _ = q.ramificationIdx _ * q.inertiaDeg _
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p q (IsDiscreteValuationRing.not_a_field _),
    integers.ramificationIdx'_eq, Ideal.inertiaDeg_eq_of_isMaximal p, resDegree_eq_finrank]
  rfl

end OAI.NumberTheory.Langlands
