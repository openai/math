module

public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import OAI.NumberTheory.Langlands.GaloisMap
import OAI.NumberTheory.Langlands.Ram.ProjectionPlus
import OAI.NumberTheory.Langlands.Ram.PairGenerator
import OAI.NumberTheory.Langlands.IndexTower
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
import OAI.NumberTheory.Langlands.ClosureHom.Open
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Herbrand subgroup rule

To compare upper filtrations as closed subgroups, compare orbits
on finite-level embeddings using the threshold characterization.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Analysis.Langlands Langlands

section

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]
  (M : Type) [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
  [Algebra L M] [NormSMulClass L M]

lemma height_tower (r : ℝ) :
    height L M (psi K L r + 1) = ramIndex K L * height K M (r + 1) := by
  rw [height, height, add_sub_cancel_right, psi_trans, add_sub_cancel_right,
    ← ramIndex_mul K L M, Nat.cast_mul]
  have he : (ramIndex K L : ℝ) ≠ 0 := by exact_mod_cast (ramIndex_pos K L).ne'
  rw [mul_comm (ramIndex K L : ℝ) (_ / _), ← div_div, div_right_comm, div_mul_cancel₀ _ he]

variable {M}

private lemma scale_iff (r : ℝ) (d : WithTop ℝ) :
    ↑(height K M (r + 1)) ≤ d ↔
      ↑(height L M (psi K L r + 1)) ≤ ramIndex K L • d := by
  rw [height_tower]
  cases d with
  | top =>
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (ramIndex_pos K L).ne'
    rw [e, succ_nsmul, WithTop.add_top]
    exact iff_of_true le_top le_top
  | coe d =>
    have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
    rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, WithTop.coe_le_coe, nsmul_eq_mul,
      mul_le_mul_iff_right₀ he]

variable [Algebra K M] [NormSMulClass K M] [IsScalarTower K L M]

theorem restrictScalars_mem_upper (σ : Gal(M/L)) (r : ℝ) :
    σ.restrictScalars K ∈ upper K M r ↔ σ ∈ upper L M (psi K L r) := by
  have h (s : ℝ) (hs : 0 ≤ s) :
      σ.restrictScalars K ∈ upper K M s ↔ σ ∈ upper L M (psi K L s) := by
    have hs' := (psi_nonneg K L).mpr hs
    have h₁ := mem_upper_cost K M (σ.restrictScalars K) (c := s + 1) (by linarith)
    have h₂ := mem_upper_cost L M σ (c := psi K L s + 1) (by linarith)
    rw [add_sub_cancel_right] at h₁ h₂
    rw [h₁, h₂, scale_iff K L, contact, contact]
    have he := pair_extension K σ.toAlgHom (AlgHom.id L M)
    change pair L σ id = ramIndex K L • pair K (σ.restrictScalars K) id at he
    rw [he]
  rcases le_total 0 r with hr | hr
  · exact h _ hr
  rw [psi_of_nonpos K L hr, upper_of_nonpos _ _ hr, upper_of_nonpos _ _ hr]
  simpa using h 0 le_rfl

theorem restrictScalars_mem_upperPlus (σ : Gal(M/L)) (r : ℝ) :
    σ.restrictScalars K ∈ upperPlus K M r ↔ σ ∈ upperPlus L M (psi K L r) := by
  rw [mem_upperPlus, mem_upperPlus]
  simp_rw [restrictScalars_mem_upper]
  constructor
  · rintro ⟨s, hs, h⟩; exact ⟨_, (psi K L).strictMono hs, h⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨s, rfl⟩ := (psi K L).surjective s
    exact ⟨_, (psi K L).lt_iff_lt.mp hs, h⟩

end

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  (f : ClosureHom K L) (hf : Continuous f.base)

include hf

private lemma orbit_cmp
    {M : Type} [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
    [Algebra L M] [NormSMulClass L M]
    (i j : M →ₐ[L] AlgClosure L) {r : ℝ} (hr : 0 ≤ r) :
    (∃ σ : AbsGal L, f.galMap σ ∈ AbsGal.upper K r ∧ σ.toAlgHom.comp i = j) ↔
      ∃ σ ∈ AbsGal.upper L (psi K L r), σ.toAlgHom.comp i = j := by
  let := normedAlgebraOfIsometry f.base (f.base.isometry_of_continuous_local hf)
  let := compNormedAlgebra K L M
  have hff := f.base.finite_of_continuous_local hf
  let lift (k : M →ₐ[L] AlgClosure L) : M →ₐ[K] AlgClosure K := {
    (f.barEquiv hff).symm.toRingHom.comp k.toRingHom with
    commutes' x := by
      apply f.bar.injective
      change f.bar ((f.barEquiv hff).symm (k (algebraMap L M (f.base x)))) = _
      rw [f.bar_barEquiv_symm, k.commutes, f.commutes] }
  have hl k x : f.bar (lift k x) = k x := f.bar_barEquiv_symm hff _
  have he k x : lift k (algebraMap L M x) = f.emb hff x := by
    apply f.bar.injective
    rw [hl, f.bar_emb, k.commutes]
  have hlaw (σ : AbsGal L) :
      (f.galMap σ).toAlgHom.comp (lift i) = lift j ↔ σ.toAlgHom.comp i = j := by
    rw [DFunLike.ext_iff, DFunLike.ext_iff]
    refine forall_congr' fun x => ?_
    change f.galMap σ (lift i x) = _ ↔ σ (i x) = j x
    rw [← f.bar.injective.eq_iff, f.bar_galMap, hl, hl]
  have hr' := (psi_nonneg K L).mpr hr
  have hk := height_le_pair (lift i) (lift j) (c := r + 1) (by linarith)
  have hL := height_le_pair i j (c := psi K L r + 1) (by linarith)
  rw [add_sub_cancel_right] at hk hL
  rw [scale_iff K L,
    ← pair_comp_isometry K (lift i) (lift j) (f.isometry_bar hf),
    show f.bar ∘ lift i = ⇑i from funext (hl i),
    show f.bar ∘ lift j = ⇑j from funext (hl j),
    ← pair_extension K i j] at hk
  rw [← hL, hk]
  constructor
  · rintro ⟨σ, hs, h⟩
    exact ⟨_, hs, (hlaw σ).mpr h⟩
  · rintro ⟨τ, ht, h⟩
    have hm : τ ∈ f.range := by
      rw [f.mem_range_iff hff]
      intro x
      have hx := DFunLike.congr_fun h (algebraMap L M x)
      change τ (lift i (algebraMap L M x)) = _ at hx
      rwa [he, he] at hx
    obtain ⟨σ, rfl⟩ := hm
    exact ⟨σ, ht, (hlaw σ).mp h⟩

open IntermediateField

private lemma comap_upper_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (AbsGal.upper K r).comap f.galMap.toMonoidHom = AbsGal.upper L (psi K L r) := by
  let H := (AbsGal.upper K r).comap f.galMap.toMonoidHom
  let J := AbsGal.upper L (psi K L r)
  have hH : (fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField
      ⟨_, (AbsGal.upper_isClosed K r).preimage f.galMap.continuous⟩
  have hJ : (fixedField J).fixingSubgroup = J :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, AbsGal.upper_isClosed ..⟩
  suffices fixedField H = fixedField J by rw [this, hJ] at hH; exact hH.symm
  ext x
  let M := FiniteGaloisIntermediateField.adjoin L {x}
  let i := M.toIntermediateField.val
  let y : M := ⟨x, FiniteGaloisIntermediateField.subset_adjoin L _ (Set.mem_singleton _)⟩
  rw [mem_fixedField_iff, mem_fixedField_iff]
  constructor
  · intro h σ hs
    obtain ⟨τ, ht, e⟩ := (orbit_cmp f hf i _ hr).mpr ⟨σ, hs, rfl⟩
    exact (DFunLike.congr_fun e.symm y).trans (h τ ht)
  · intro h σ hs
    obtain ⟨τ, ht, e⟩ := (orbit_cmp f hf i _ hr).mp ⟨σ, hs, rfl⟩
    exact (DFunLike.congr_fun e.symm y).trans (h τ ht)

theorem comap_upper (r : ℝ) :
    (AbsGal.upper K r).comap f.galMap.toMonoidHom = AbsGal.upper L (psi K L r) := by
  rcases le_total 0 r with hr | hr
  · exact comap_upper_nonneg f hf hr
  rw [psi_of_nonpos K L hr, AbsGal.upper_of_nonpos _ hr, AbsGal.upper_of_nonpos _ hr]
  simpa using comap_upper_nonneg f hf (show (0 : ℝ) ≤ 0 from le_rfl)

open Topology

theorem comap_upperPlus (r : ℝ) :
    (AbsGal.upperPlus K r).comap f.galMap.toMonoidHom =
      AbsGal.upperPlus L (psi K L r) := by
  apply le_antisymm
  · intro σ hs
    have hff := f.base.finite_of_continuous_local hf
    have ho : IsOpenEmbedding f.galMap :=
      ⟨(f.galMap.continuous.isClosedEmbedding (f.injective_galMap hff)).isEmbedding,
        f.isOpen_range hff⟩
    by_contra hn
    let S := (AbsGal.upperPlus L (psi K L r) : Set (AbsGal L))ᶜ
    have hsop : IsOpen (f.galMap '' S) :=
      ho.isOpenMap _ (AbsGal.upperPlus_isClosed ..).isOpen_compl
    have hiss : f.galMap '' S ∈ nhds (f.galMap σ) := hsop.mem_nhds ⟨_, hn, rfl⟩
    obtain ⟨s, hlt, _, ht, τ, hm, rfl⟩ :=
      exists_upper_of_plus K hs (p := (· ∈ f.galMap '' S)) hiss
    apply hm
    apply AbsGal.upper_le_upperPlus L ((psi K L).strictMono hlt)
    rw [← comap_upper f hf]
    exact ht
  · apply AbsGal.upperPlus_le
    · exact (AbsGal.upperPlus_isClosed ..).preimage f.galMap.continuous
    intro s hs
    obtain ⟨s, rfl⟩ := (psi K L).surjective s
    rw [← comap_upper f hf]
    exact Subgroup.comap_mono (AbsGal.upper_le_upperPlus K ((psi K L).lt_iff_lt.mp hs))

end OAI.NumberTheory.Langlands.Ram
