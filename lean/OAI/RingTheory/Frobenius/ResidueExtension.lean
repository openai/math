module

public import OAI.RingTheory.Frobenius.OrthonormalBasis
public import OAI.Analysis.Nonarchimedean.Unramified.Basic
import OAI.RingTheory.Frobenius.ExtendBasis
import OAI.RingTheory.Frobenius.FieldExtension

/-!
# Finite extensions and residue p-rank

Realize the residue fields of subfields of an ultrametric field inside its residue
field. Independent residue vectors lift to independent vectors, so finite extensions
induce finite residue extensions. The latter preserve p-rank. An orthonormal p-basis
supplies generators of the residue subfield over its p-th powers.
-/

@[expose] public section
noncomputable section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

universe u

section Subfields
variable {Z : Type u} [Field Z] {A B C : Subfield Z}

/-- Subfield inclusion with finite degree. -/
def FiniteSubfieldExtension (A B : Subfield Z) : Prop :=
  ∃ _ : Fact (A ≤ B), FiniteDimensional A B

theorem FiniteSubfieldExtension.le (h : FiniteSubfieldExtension A B) : A ≤ B :=
  h.choose.out

theorem FiniteSubfieldExtension.mk (A B : Subfield Z) [Fact (A ≤ B)] [FiniteDimensional A B] :
    FiniteSubfieldExtension A B :=
  ⟨inferInstance, inferInstance⟩

theorem FiniteSubfieldExtension.refl (A : Subfield Z) : FiniteSubfieldExtension A A :=
  ⟨⟨le_rfl⟩, inferInstanceAs (Module.Finite A A)⟩

theorem FiniteSubfieldExtension.trans (h : FiniteSubfieldExtension A B) (h' :
    FiniteSubfieldExtension B C) : FiniteSubfieldExtension A C := by
  have : Fact (A ≤ C) := ⟨h.le.trans h'.le⟩
  obtain ⟨_, _⟩ := h
  obtain ⟨_, _⟩ := h'
  exact ⟨this, FiniteDimensional.trans A B C⟩

theorem FiniteSubfieldExtension.adjoin {s : Set Z} (hs : s.Finite)
    (ha : ∀ x ∈ s, IsAlgebraic A x) :
    FiniteSubfieldExtension A (A ⊔ Subfield.closure s) := by
  have he : (IntermediateField.adjoin A s).toSubfield = A ⊔ Subfield.closure s := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      show Set.range (algebraMap A Z) = ↑A from Subtype.range_coe, Subfield.closure_eq]
  rw [← he]
  have := hs.to_subtype
  exact ⟨⟨he.symm ▸ le_sup_left⟩, IntermediateField.finiteDimensional_adjoin
    (fun x hx ↦ (ha x hx).isIntegral)⟩

theorem FiniteSubfieldExtension.extend (h : FiniteSubfieldExtension A B) (hAC : A ≤ C) :
    FiniteSubfieldExtension C (C ⊔ B) := by
  obtain ⟨hAB, hfin⟩ := h
  have : Fact (A ≤ C) := ⟨hAC⟩
  let b := Module.finBasis A B
  let s := Set.range (B.subtype ∘ b)
  have he : C ⊔ B = C ⊔ Subfield.closure s := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le_sup le_rfl (Subfield.closure_le.mpr ?_))
    · intro x hx
      rw [show x = B.subtype ⟨x, hx⟩ from rfl, ← b.sum_repr ⟨x, hx⟩, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (SetLike.le_def.mp le_sup_left (hAC (b.repr _ i).property))
        (SetLike.le_def.mp le_sup_right (Subfield.subset_closure ⟨i, rfl⟩))
    · exact Set.range_subset_iff.mpr (fun i ↦ (b i).property)
  rw [he]
  apply FiniteSubfieldExtension.adjoin (Set.finite_range _)
  rintro _ ⟨i, rfl⟩
  exact ((IsAlgebraic.of_finite A (b i)).algHom (IsScalarTower.toAlgHom A B Z)).tower_top C

variable {p : ℕ}

theorem FiniteSubfieldExtension.pRank [Fact p.Prime] [CharP Z p] (h : FiniteSubfieldExtension A B) :
    pRank p B = pRank p A := by
  obtain ⟨_, _⟩ := h
  exact pRank_eq_of_finite p A B

end Subfields

/-! ### Residue fields inside the residue of the ambient field -/

variable {Z : Type u} [NormedField Z] [IsUltrametricDist Z]

def residueInclusion (A : Subfield Z) : ResidueRing A →+* ResidueRing Z :=
  ResidueRing.map ⟨A.subtype, fun _ ↦ le_rfl⟩

theorem residueInclusion_residue (A : Subfield Z) (x : A) :
    residueInclusion A (residue x) = residue (x : Z) :=
  (residue_map_of_isometry _ (fun _ _ ↦ rfl) _).symm

/-- The canonical copy of the residue field of `A` inside that of `Z`. -/
def residueSubfield (A : Subfield Z) : Subfield (ResidueRing Z) :=
  (residueInclusion A).fieldRange

variable {A B : Subfield Z} {p : ℕ}

theorem residue_mem_residueSubfield {x : Z} (hx : x ∈ A) : residue x ∈ residueSubfield A :=
  ⟨_, residueInclusion_residue _ ⟨x, hx⟩⟩

theorem residueSubfield_lift {x : ResidueRing Z} (hx : x ∈ residueSubfield A) :
    ∃ y ∈ A, ‖y‖ ≤ 1 ∧ residue y = x := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := exists_residue z
  exact ⟨y, y.property, hy, (residueInclusion_residue A y).symm⟩

theorem residueSubfield_mono : Monotone (residueSubfield (Z := Z)) := by
  intro A B h x hx
  obtain ⟨_, hy, _, rfl⟩ := residueSubfield_lift hx
  exact residue_mem_residueSubfield (h hy)

def residueSubfieldEquiv (A : Subfield Z) : ResidueRing A ≃+* residueSubfield A :=
  (residueInclusion A).rangeRestrictFieldEquiv

theorem pRank_residueSubfield (A : Subfield Z) : pRank p (ResidueRing A) = pRank p (residueSubfield A) :=
  pRank_ringEquiv p (residueSubfieldEquiv A)

private theorem linearIndependent_lift [Fact (A ≤ B)] [Fact (residueSubfield A ≤ residueSubfield B)]
    {ι : Type u} (b : ι → residueSubfield B) (h : LinearIndependent (residueSubfield A) b)
    (v : ι → B) (hv : ∀ i, ‖(v i : Z)‖ ≤ 1) (hb : ∀ i, residue (v i : Z) = (b i : ResidueRing Z)) :
    LinearIndependent A v := by
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  by_contra hi0
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image s (fun i ↦ ‖c i‖) ⟨i, hi⟩
  have hjp : 0 < ‖c j‖ := (norm_pos_iff.mpr hi0).trans_le (hm i hi)
  let a (i : ι) := (c j : Z)⁻¹ * c i
  have ha i (hi : i ∈ s) : ‖a i‖ ≤ 1 := by
    unfold a
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (show 0 < ‖(c j : Z)‖ from hjp), mul_one]
    exact hm i hi
  have hz : ∑ i ∈ s, a i * (v i : Z) = 0 := by
    simp only [a, mul_assoc, ← Finset.mul_sum]
    change _ * ∑ i ∈ s, B.subtype (c i • v i) = 0
    rw [← map_sum, hc, map_zero, mul_zero]
  let d (i : ι) : residueSubfield A := ⟨residue (a i), residue_mem_residueSubfield
    (mul_mem (inv_mem (c j).property) (c i).property)⟩
  have H : ∑ i ∈ s, d i • b i = 0 := by
    apply (residueSubfield B).subtype.injective
    rw [map_sum, map_zero, ← residue_zero, ← hz, residue_sum]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [residue_mul (ha i hi) (hv i), hb]; rfl
    · intro i hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i hi)).trans (hv i)
  have hj0 : residue (a j) = 0 :=
    congrArg Subtype.val (linearIndependent_iff'.mp h s d H j hj)
  rw [show a j = 1 from inv_mul_cancel₀ (norm_pos_iff.mp hjp), residue_one] at hj0
  exact one_ne_zero hj0

theorem FiniteSubfieldExtension.on_residue (h : FiniteSubfieldExtension A B) :
    FiniteSubfieldExtension (residueSubfield A) (residueSubfield B) := by
  have : Fact (residueSubfield A ≤ residueSubfield B) := ⟨residueSubfield_mono h.le⟩
  obtain ⟨_, _⟩ := h
  let b := Module.Free.chooseBasis (residueSubfield A) (residueSubfield B)
  choose v hm hv hb using fun i ↦ residueSubfield_lift (b i).property
  have := (linearIndependent_lift b b.linearIndependent (fun i ↦ ⟨v i, hm i⟩) hv hb).finite
  exact ⟨inferInstance, Module.Finite.of_basis b⟩

theorem FiniteSubfieldExtension.reduction_infinite (h : FiniteSubfieldExtension A B)
    (hi : Infinite (ResidueRing B)) : Infinite (ResidueRing A) := by
  refine ⟨fun hf ↦ ?_⟩
  have : Finite (residueSubfield A) := Finite.of_injective (residueSubfieldEquiv A).symm
      (residueSubfieldEquiv A).symm.injective
  obtain ⟨_, _⟩ := h.on_residue
  have : Finite (residueSubfield B) := Module.finite_of_finite (residueSubfield A)
  have := Finite.of_injective (residueSubfieldEquiv B) (residueSubfieldEquiv B).injective
  exact hi.false

variable [Fact p.Prime] [CharP Z p]

theorem IsOrthonormalPBasis.residueSubfield_le {F : Subfield Z} {ι : Type} [Finite ι] {x : ι → F}
    (h : IsOrthonormalPBasis p x) {P : Subfield (ResidueRing Z)}
    (hp : ∀ z ∈ residueSubfield F, z ^ p ∈ P) (hx : ∀ i, Reduction.residue (x i : Z) ∈ P) :
    residueSubfield F ≤ P := by
  rintro _ ⟨z, rfl⟩
  exact h.residue.spanning.map_mem (residueInclusion F) P (fun a ↦ hp _ ⟨_, rfl⟩)
    (fun i ↦ (residueInclusion_residue F (x i)).symm ▸ hx i) z

end OAI.RingTheory.Frobenius
