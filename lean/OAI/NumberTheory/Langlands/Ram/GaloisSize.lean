module

public import OAI.NumberTheory.Langlands.Ram.Upper
public import OAI.NumberTheory.Langlands.Ram.UpperSize
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Sizes and clipped contact sums in Galois extensions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]
  [IsGalois K L]

private lemma exists_equiv :
    ∃ e : Gal(L/K) ≃ (L →ₐ[K] AlgClosure L), ∃ f : L →ₐ[K] AlgClosure L,
      ∀ σ, pair K f (e σ) = contact σ := by
  have := LocalFld.finiteDimensional K L
  let f := IsScalarTower.toAlgHom K L (AlgClosure L)
  let i (σ : Gal(L/K)) := f.comp σ.toAlgHom
  have hi : Function.Bijective i := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun σ τ h ↦ AlgEquiv.ext fun x ↦ f.injective (DFunLike.congr_fun h x),?_⟩
    rw [AlgHom.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  refine ⟨Equiv.ofBijective i hi,f,fun σ ↦ ?_⟩
  rw [pair_comm]
  exact pair_comp_isometry K σ id (isometry_algebraMap L (AlgClosure L))

omit [IsGalois K L] [LocalFld K] [IsUltrametricDist K] in
private lemma towerNorm : NormSMulClass K (AlgClosure L) :=
  normSMulClass_of_norm_algebraMap (fun _ ↦ by
    rw [IsScalarTower.algebraMap_apply K L, norm_algebraMap']
    exact (isometry_algebraMap K L).norm_map_of_map_zero (map_zero _) _)

theorem sum_clip_contact [FiniteDimensional K L] {c : ℝ} (hc : 0 ≤ c) :
    ∑ σ : Gal(L/K), clip (height K L c) (contact σ) = c := by
  have := towerNorm K L
  obtain ⟨e,f,h⟩ := exists_equiv K L
  refine Eq.trans ?_ (sum_clip_height f hc)
  exact Fintype.sum_equiv e _ _ fun σ ↦ by rw [h]

theorem card_upper (r : ℝ) : Nat.card (upper K L r) = upperSize K L r := by
  have := towerNorm K L
  obtain ⟨e,f,h⟩ := exists_equiv K L
  have k {s : ℝ} (hs : -1 < s) : Nat.card (upper K L s) = upperSize K L s := by
    rw [upperSize_card f hs]
    apply Nat.card_congr
    refine e.subtypeEquiv fun σ ↦ ?_
    rw [h, ← mem_upper_cost K L σ (by linarith), add_sub_cancel_right]
  rcases le_or_gt r 0 with hr|hr
  · rw [upper_of_nonpos K L hr, upperSize_of_nonpos K L hr]
    simpa using k (s := 0) (by norm_num)
  · exact k (by linarith)

lemma card_upperPlus_le (r : ℝ) : Nat.card (upperPlus K L r) ≤ upperSize K L r := by
  have := LocalFld.finiteDimensional K L
  rw [← card_upper]
  exact Subgroup.card_le_of_le (upperPlus_le_upper K L r)

open scoped Classical

variable {K L} [FiniteDimensional K L]

/-- Join-depth sum outside any cluster cutting at a threshold.
Contacts inside may include some tied at the threshold. -/
theorem sum_contactR_out_cut (J : Subgroup Gal(L/K)) {c : ℝ} (hc : 0 ≤ c)
    (hin : ∀ σ ∈ J, ↑(height K L c) ≤ contact σ)
    (hout : ∀ σ ∉ J, contact σ ≤ ↑(height K L c)) :
    ∑ σ : {σ : Gal(L/K) // σ ∉ J}, contactR σ.val =
      c - Nat.card J * height K L c := by
  let d := height K L c
  have hi (σ : J) : clip d (contact σ.val) = d := by
    rw [← WithTop.coe_eq_coe, coe_clip, min_eq_left (hin σ σ.prop)]
  have ho (σ : {σ : Gal(L/K) // σ ∉ J}) :
      clip d (contact σ.val) = contactR σ.val := by
    have hn : σ.val ≠ 1 := fun e ↦ σ.prop (e.symm ▸ J.one_mem)
    rw [← WithTop.coe_eq_coe, coe_clip, min_eq_right (hout σ σ.prop), coe_contactR hn]
  rw [eq_sub_iff_add_eq, add_comm]
  refine Eq.trans ?_ (sum_clip_contact K L hc)
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ J)]
  congr 1
  · rw [Finset.sum_congr rfl (fun σ _ ↦ hi σ), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  · exact Finset.sum_congr rfl (fun σ _ ↦ (ho σ).symm)

variable (K L)

theorem sum_contactR_out_upperPlus {c : ℝ} (hc : 0 ≤ c) :
    ∑ σ : {σ : Gal(L/K) // σ ∉ upperPlus K L (c-1)}, contactR σ.val =
      c - Nat.card (upperPlus K L (c-1)) * height K L c :=
  sum_contactR_out_cut _ hc
    (fun σ h ↦ ((mem_upperPlus_cost K L σ hc).mp h).le)
    (fun σ h ↦ le_of_not_gt (mt (mem_upperPlus_cost K L σ hc).mpr h))

theorem sum_contactR_out_upper {c : ℝ} (hc : 0 < c) :
    ∑ σ : {σ : Gal(L/K) // σ ∉ upper K L (c-1)}, contactR σ.val =
      c - Nat.card (upper K L (c-1)) * height K L c :=
  sum_contactR_out_cut _ hc.le
    (fun σ ↦ (mem_upper_cost K L σ hc).mp)
    (fun σ h ↦ (lt_of_not_ge (mt (mem_upper_cost K L σ hc).mpr h)).le)

end OAI.NumberTheory.Langlands.Ram
