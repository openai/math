module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
public import OAI.NumberTheory.Transcendence.Groups.Affine.Independence
public import Mathlib.FieldTheory.IntermediateField.Basic
import OAI.NumberTheory.Transcendence.Groups.Affine.Units
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Extracting variables

For rings A ⊆ B with A = B ∩ F for a field F, say we have generators
x for B over A such that the shifted locus — Zariski closure of
σ(x)−x for automorphisms over F — is defined over the ground field
k ⊆ A. We show this makes B polynomial over A.

Indeed this shifted locus is then a vector space; pick pivot coordinates.
The corresponding x's are algebraically independent over F, and the
remainder are linear in these over k up to constants in B ∩ F.
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Matrix

variable {n : Type}

section

variable (F : Type) [Field F] [Algebra F ℂ]

/-- Zariski closure of shifts σ(x)−x over F. -/
@[expose] def shiftLocus (x : n → ℂ) : Set (n → ℂ) :=
  zClosure (range fun σ : ℂ ≃ₐ[F] ℂ => twist σ.toRingEquiv x - x)

variable {F} {x : n → ℂ}

lemma shift_mem_locus (σ : ℂ ≃ₐ[F] ℂ) :
    twist σ.toRingEquiv x - x ∈ shiftLocus F x :=
  subset_zClosure ⟨σ, rfl⟩

lemma shiftLocus_submodule (h : DefinedOver F (shiftLocus F x)) :
    ∃ S : Submodule ℂ (n → ℂ), ↑S = shiftLocus F x := by
  let J := shiftLocus F x
  have hc : ZClosed J := zClosed_zClosure
  have hz : (0 : n → ℂ) ∈ J := by
    have h0 : twist (RingEquiv.refl ℂ) x - x ∈ J := shift_mem_locus .refl
    simpa using h0
  have hadd {u v} (hu : u ∈ J) (hv : v ∈ J) : u + v ∈ J := by
    refine zClosure_minimal ?_ (hc.preimage (regular_const.add regular_id)) hv
    rintro _ ⟨σ, rfl⟩
    have e := h.image_twist (fixes_algEquiv σ)
    unfold shiftLocus at e
    rw [image_twist_zClosure] at e
    refine zClosure_minimal ?_ (hc.preimage (regular_id.add regular_const))
      (show u ∈ _ from e.ge hu)
    rintro _ ⟨_, ⟨τ,rfl⟩, rfl⟩
    simp only [mem_preimage, id_eq, twist_sub, ← twist_trans, sub_add_sub_cancel]
    exact shift_mem_locus (τ.trans σ)
  refine ⟨{ carrier := J, zero_mem' := hz, add_mem' := hadd, smul_mem' := ?_ }, rfl⟩
  intro c u hu
  have hden : zClosure (range (Nat.cast : ℕ → ℂ)) = univ :=
    zClosure_eq_univ_of_infinite (infinite_range_of_injective Nat.cast_injective)
  refine zClosure_minimal ?_ (hc.preimage (regular_id.smul regular_const))
    (hden.ge (mem_univ c))
  rintro _ ⟨i, rfl⟩
  change (i : ℂ) • u ∈ J
  induction i with
  | zero => simpa
  | succ i ih => simpa [add_smul] using hadd ih hu

lemma ai_of_shiftLocus {m : Type} {f : m → n}
    (hs : ∀ u, ∃ v ∈ shiftLocus F x, v ∘ f = u) :
    AlgebraicIndependent F (x ∘ f) := by
  rw [ai_iff_zClosureOver]
  refine eq_univ_of_forall fun u => ?_
  obtain ⟨v, hv, he⟩ := hs (u - x ∘ f)
  rw [← eq_sub_iff_add_eq.mp he]
  refine zClosure_minimal ?_ (zClosed_zClosureOver.preimage
    ((show Regular (fun v : n → ℂ => v ∘ f) from regular_pi fun i =>
      regular_apply (f i)).add regular_const)) hv
  rintro _ ⟨σ, rfl⟩
  change twist σ.toRingEquiv (x ∘ f) - x ∘ f + x ∘ f ∈ zClosureOver F {x ∘ f}
  rw [sub_add_cancel]
  exact twist_mem_zClosureOver (fixes_algEquiv σ) (mem_singleton _)

end

variable {K : Type} [Field K] [Algebra K ℂ] {F : IntermediateField K ℂ}

/-- Variable extraction with ground-field-defined shifts. -/
lemma additive_variables [Fintype n] {A B : Subalgebra K ℂ}
    (hA : B ⊓ F.toSubalgebra = A)
    {x : n → ℂ} (hB : B = A ⊔ Algebra.adjoin K (range x))
    (h : DefinedOver K (shiftLocus F x)) :
    ∃ s : Set ℂ, AlgebraicIndependent F ((↑) : s → ℂ) ∧ B = A ⊔ Algebra.adjoin K s := by
  obtain ⟨S, he⟩ := shiftLocus_submodule (F := F) (fun σ hσ => h σ (hσ.of_tower K))
  have hdef : DefinedOver K (SetLike.coe S) := he.symm ▸ h
  obtain ⟨M, f, hM, -, hr, hf⟩ := hdef.exists_mat_pivot (Fintype.card_fin _).symm
  have left (u) : (M *ᵥ u) ∘ f = u := by
    change M.submatrix f id *ᵥ u = u
    rw [hf, one_mulVec]
  rw [← hr] at he
  have right (v) (hv : v ∈ shiftLocus F x) : M *ᵥ (v ∘ f) = v := by
    obtain ⟨u, rfl⟩ := he.ge hv
    change M *ᵥ ((M *ᵥ u) ∘ f) = _
    rw [left]
    rfl

  let y := M *ᵥ (x ∘ f)
  have hd : IsRationalPoint F (x - y) := by
    intro σ hσ
    rw [twist_sub]
    unfold y
    rw [twist_matrix_mulVec, hM σ (hσ.of_tower K), sub_eq_sub_iff_sub_eq_sub,
      ← mulVec_sub]
    exact (right _ (shift_mem_locus hσ.algEquiv)).symm

  refine ⟨range (x ∘ f), (ai_of_shiftLocus fun u =>
    ⟨M *ᵥ u, he.le ⟨u, rfl⟩, left u⟩).coe_range, ?_⟩
  let T := Algebra.adjoin K (range (x ∘ f))
  have hle : A ⊔ T ≤ B := (sup_le_sup_left
    (Algebra.adjoin_mono (range_comp_subset_range f x)) A).trans hB.ge
  refine le_antisymm (hB.le.trans (sup_le le_sup_left (Algebra.adjoin_le
    (range_subset_iff.mpr fun i => ?_)))) hle
  have hx : x i ∈ B := hB.ge ((show Algebra.adjoin K (range x) ≤ _ from le_sup_right)
    (Algebra.subset_adjoin (mem_range_self i)))
  have hy : y i ∈ A ⊔ T := by
    refine (show T ≤ A ⊔ T from le_sup_right) ?_
    change ∑ j, M i j * (x ∘ f) j ∈ T
    refine sum_mem fun j _ => mul_mem ?_ (Algebra.subset_adjoin (mem_range_self j))
    obtain ⟨c,hc⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp hM i j)
    exact hc ▸ T.algebraMap_mem c
  have he' : x i - y i ∈ A := hA.le ⟨sub_mem hx (hle hy),
    isRationalPoint_iff_mem.mp (isRationalPoint_pi_iff.mp hd i)⟩
  simpa using add_mem ((show A ≤ A ⊔ T from le_sup_left) he') hy

end OAI.NumberTheory.Transcendence.Groups
