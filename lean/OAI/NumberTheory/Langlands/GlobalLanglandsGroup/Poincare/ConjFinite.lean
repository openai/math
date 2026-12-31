module

public import OAI.NumberTheory.Langlands.BasicTop
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Discreteness modulo center via finitely many conjugation tests

Used for Paper 6 pu:globalization.
-/

public section

open Set

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

variable {R : Type} [CommRing R] {n : ℕ}

lemma scalar_proper [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [NeZero n] :
    IsProperMap (MGL.scalar (Fin n) (R := R)) := by
  let e : MGL n R → R × Rᵐᵒᵖ := fun g ↦ (g.val 0 0, .op ((g⁻¹).val 0 0))
  have he : Continuous e := (MGL.continuous_entry 0 0).prodMk
    (MulOpposite.continuous_op.comp ((MGL.continuous_entry 0 0).comp continuous_inv))
  refine isProperMap_of_comp_of_t2 MGL.continuous_scalar he ?_
  have : e ∘ MGL.scalar (Fin n) = (Units.embedProduct R : Rˣ → _) := by
    funext t
    simp only [Function.comp_apply, e, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    rfl
  rw [this]
  exact Units.isClosedEmbedding_embedProduct.isProperMap

lemma mem_center_of_root {a : MGL n R}
    (ha : ∀ i j : Fin n, ∀ h : i ≠ j, MGL.root h 1 * a = a * MGL.root h 1) :
    a ∈ Subgroup.center (MGL n R) := by
  refine Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    (Matrix.mem_range_scalar_of_commute_single fun i j h ↦ ?_)
  have e := congrArg Units.val (ha i j h)
  rw [Units.val_mul, Units.val_mul, MGL.val_root, Matrix.transvection, add_mul, mul_add,
    one_mul, mul_one] at e
  exact add_left_cancel e

variable {Γ G Z L : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group L]

lemma finite_mod_center {ι : Type} [Finite ι] (b : ι → Γ)
    (rat : Γ →* G) (hr : ∀ C : Set G, IsCompact C → (rat ⁻¹' C).Finite)
    (z : Z → G) (hz : ∀ t x, z t * x = x * z t)
    (p : Γ →* L) (hp : ∀ a, (∀ i, b i * a = a * b i) → p a = 1)
    {S : Set G} (hS : IsCompact S) :
    (p '' {a | ∃ t, z t * rat a ∈ S}).Finite := by
  let d (a : Γ) (i : ι) := a * b i * a⁻¹
  have hp' : Function.FactorsThrough p d := by
    intro u v h
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    refine hp _ fun i ↦ ?_
    have hi : u * b i * u⁻¹ = v * b i * v⁻¹ := congrFun h i
    rw [← mul_assoc, ← inv_mul_cancel_left u (b i * u⁻¹), ← mul_assoc u,
      hi, mul_assoc, inv_mul_cancel_right, mul_assoc]
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff _).mp hp'
  rw [he, image_comp]
  refine Set.Finite.image _ ?_
  let f (i : ι) (x : G) := x * rat (b i) * x⁻¹
  have hf (i) : (rat ⁻¹' (f i '' S)).Finite :=
    hr _ (hS.image ((continuous_id'.mul continuous_const).mul continuous_inv))
  refine (Set.Finite.pi' hf).subset ?_
  rintro _ ⟨a, ⟨t, ht⟩, rfl⟩ i
  refine ⟨_, ht, ?_⟩
  unfold f d
  rw [map_mul, map_mul, map_inv, mul_inv_rev, ← mul_assoc, mul_assoc (z t),
    mul_assoc (z t), hz, mul_inv_cancel_right]

lemma finite_mod_center_gl
    (rat : MGL n R →* G) (hr : ∀ C : Set G, IsCompact C → (rat ⁻¹' C).Finite)
    (z : Z → G) (hz : ∀ t x, z t * x = x * z t)
    (p : MGL n R →* L) (hp : Subgroup.center (MGL n R) ≤ p.ker)
    {S : Set G} (hS : IsCompact S) :
    (p '' {a | ∃ t, z t * rat a ∈ S}).Finite :=
  finite_mod_center (fun i : {i : Fin n × Fin n // i.1 ≠ i.2} ↦ MGL.root i.2 1)
    rat hr z hz p (fun _ h ↦ hp (mem_center_of_root (fun i j hij ↦ h ⟨(i, j), hij⟩))) hS

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
