module

public import OAI.NumberTheory.Langlands.LocalFieldFinite
public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import OAI.NumberTheory.Langlands.FiniteFrob
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Valuation.Integral

/-!
# Residue Galois homomorphism

For an algebraic extension of nonarchimedean local fields (with no
finiteness requirement on the top field), reduce Galois automorphisms
to the residue fields, as a continuous group homomorphism.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands
open IsLocalRing Filter Topology

theorem continuous_to_gal {K L G : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [TopologicalSpace G]
    {f : G → Gal(L/K)} (h : ∀ g x, ∀ᶠ g' in 𝓝 g, f g' x = f g x) :
    Continuous f := by
  let : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  let i : Gal(L/K) → L → L := fun g x ↦ g x
  have hi : Continuous i :=
    continuous_pi fun x ↦ continuous_iff_continuousAt.mpr fun g ↦
      (tendsto_pure.mpr (eventually_gal_apply_eq g x)).mono_right (pure_le_nhds _)
  refine (hi.isClosedEmbedding DFunLike.coe_injective).isEmbedding.continuous_iff.mpr ?_
  exact continuous_pi fun x ↦ continuous_iff_continuousAt.mpr fun g ↦
    (tendsto_pure.mpr (h g x)).mono_right (pure_le_nhds _)

section

variable {L : Type} [NormedField L] [IsUltrametricDist L]

lemma integers.isIntegral_iff (x : L) : IsIntegral (integers L) x ↔ ‖x‖ ≤ 1 := by
  have hv : NormedField.valuation.Integers (integers L) (R := L) :=
    Valuation.integer.integers _
  exact hv.isIntegral_iff_v_le_one

open Polynomial in
/-- Residue field of an algebraically closed nonarchimedean field. -/
instance [IsAlgClosed L] : IsAlgClosed (ResidueField (integers L)) := by
  apply IsAlgClosed.of_exists_root
  intro p mp hp
  obtain ⟨q, hm, hd, mq⟩ := lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective (residue (integers L)) residue_surjective p) mp
  let f := algebraMap (integers L) L
  have pos : 0 < (q.map f).degree := by
    rw [← natDegree_pos_iff_degree_pos, mq.natDegree_map, hd]
    exact hp.natDegree_pos
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ pos.ne'
  have hxi : IsIntegral (integers L) x := ⟨q, mq, (eval_map _ _).symm.trans hx⟩
  let y : integers L := ⟨x, (integers.isIntegral_iff x).mp hxi⟩
  have hy : q.eval y = 0 := by
    apply Subtype.ext
    show f (q.eval y) = 0
    rw [← eval_map_apply]; exact hx
  exact ⟨residue _ y, by rw [← hm, eval_map_apply, hy, map_zero]⟩

end

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [Algebra K L] [NormSMulClass K L]
  [Algebra.IsAlgebraic K L]

open IntermediateField

omit [LocalFld K] [IsUltrametricDist K] [NormSMulClass K L] in
/-- Any residue comes from a finite extension. -/
lemma residue_fin (x : resField L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ y, algebraMap (resField E) (resField L) y = x := by
  obtain ⟨t, rfl⟩ := residue_surjective x
  let E := K⟮(t : L)⟯
  let t' : integers E := ⟨AdjoinSimple.gen K (t : L), t.prop⟩
  refine ⟨E, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _), residue _ t', ?_⟩
  exact ResidueField.algebraMap_residue _

instance : Algebra.IsAlgebraic (ResidueField (integers K)) (ResidueField (integers L)) where
  isAlgebraic x := by
    obtain ⟨E, h, y, rfl⟩ := residue_fin K L x
    exact (Algebra.IsAlgebraic.isAlgebraic y).algebraMap

instance : IsGalois (ResidueField (integers K)) (ResidueField (integers L)) :=
  isGalois_of_finite_base _ _

instance [IsAlgClosed L] : IsAlgClosure (ResidueField (integers K)) (ResidueField (integers L)) :=
  ⟨inferInstance, inferInstance⟩

omit [IsUltrametricDist K] [IsUltrametricDist L] in
@[simp] theorem norm_gal_apply (σ : Gal(L/K)) (x : L) : ‖σ x‖ = ‖x‖ :=
  norm_apply_of_isAlgebraic σ.toAlgHom x (Algebra.IsAlgebraic.isAlgebraic _)

private def galIntAux (σ : Gal(L/K)) (x : integers L) : integers L :=
  ⟨σ x, by rw [mem_integers, norm_gal_apply]; exact x.prop⟩

/-- Galois action on the integers of an algebraic extension. -/
def integers.gal : Gal(L/K) →* Gal(integers L/integers K) where
  toFun σ := {
    toFun := galIntAux K L σ
    invFun := galIntAux K L σ.symm
    left_inv x := Subtype.ext (σ.symm_apply_apply (x : L))
    right_inv x := Subtype.ext (σ.apply_symm_apply (x : L))
    map_mul' x y := Subtype.ext (map_mul σ (x : L) (y : L))
    map_add' x y := Subtype.ext (map_add σ (x : L) (y : L))
    commutes' x := Subtype.ext (σ.commutes x) }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma integers.coe_gal (σ : Gal(L/K)) (x : integers L) :
    (integers.gal K L σ x : L) = σ x := by rfl

/-- Reduction morphism of Galois groups. -/
def residueGal : Gal(L/K) →ₜ* Gal(resField L/resField K) where
  toFun σ := ResidueField.mapAlgEquiv' (integers.gal K L σ)
  map_one' := by
    ext x
    obtain ⟨x, rfl⟩ := residue_surjective x
    rw [ResidueField.mapAlgEquiv'_residue, map_one]
    rfl
  map_mul' σ τ := by
    ext x
    obtain ⟨x, rfl⟩ := residue_surjective x
    rw [AlgEquiv.mul_apply, ResidueField.mapAlgEquiv'_residue, map_mul, AlgEquiv.mul_apply]
    rfl
  continuous_toFun := by
    refine continuous_to_gal fun σ x ↦ ?_
    obtain ⟨x, rfl⟩ := residue_surjective x
    filter_upwards [eventually_gal_apply_eq σ (x : L)] with τ h
    rw [ResidueField.mapAlgEquiv'_residue, ResidueField.mapAlgEquiv'_residue]
    exact congrArg _ (Subtype.ext h)

@[simp] lemma residueGal_residue (σ : Gal(L/K)) (x : integers L) :
    residueGal K L σ (residue _ x) = residue _ (integers.gal K L σ x) := by
  exact ResidueField.mapAlgEquiv'_residue _ _

end OAI.NumberTheory.Langlands
