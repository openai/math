module

public import OAI.NumberTheory.Langlands.MaxK
public import OAI.NumberTheory.Langlands.Parabolic

import OAI.NumberTheory.Langlands.MGL.Unitary
import OAI.NumberTheory.Langlands.RCLike

/-!
# Maximal compact subgroups and Levis

Over a local field the standard maximal compact is compatible with
block inclusion, parabolic projection, and transpose.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

private lemma entry_criterion (K : Type) [NontriviallyNormedField K] [LocalFld K] :
    ∃ c : K → K → Prop, c 0 0 ∧
      ∀ {n} (g : MGL n K), g ∈ maxK n K ↔ ∀ i j, c (g.val i j) (g⁻¹.val j i) := by
  rcases LocalFld.dichotomy K with h | h
  · let := archRCLike K
    exact ⟨fun x y ↦ y = star x, (star_zero _).symm, fun g ↦
      mem_maxK_iff_inv_apply.trans forall_comm⟩
  · refine ⟨fun x y ↦ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1, by simp, ?_⟩
    intro n g
    simp only [mem_maxK_iff, forall_and]
    exact and_congr Iff.rfl forall_comm

namespace MGL

lemma transpose_mem_maxK {g : MGL n K} (h : g ∈ maxK n K) :
    g.transpose ∈ maxK n K := by
  obtain ⟨_, -, hc⟩ := entry_criterion K
  exact (hc _).mpr (fun i j ↦ (hc _).mp h j i)

lemma contragredient_mem_maxK {g : MGL n K} (h : g ∈ maxK n K) :
    contragredient g ∈ maxK n K :=
  transpose_mem_maxK ((maxK n K).inv_mem h)

lemma contragredient_mem_maxK_iff {g : MGL n K} :
    contragredient g ∈ maxK n K ↔ g ∈ maxK n K :=
  ⟨fun h ↦ by simpa only [contragredient_contragredient] using contragredient_mem_maxK h,
    contragredient_mem_maxK⟩

lemma transpose_mem_maxK_iff {g : MGL n K} :
    g.transpose ∈ maxK n K ↔ g ∈ maxK n K :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using transpose_mem_maxK h, transpose_mem_maxK⟩

end MGL

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

lemma proj_mem_maxK (g : s.parabolic K) (hg : g.val ∈ maxK n K) (i : ι) :
    s.proj g i ∈ maxK (s.size i) K := by
  obtain ⟨_, -, hc⟩ := entry_criterion K
  exact (hc _).mpr (fun x y ↦ (hc _).mp hg (s.coord i x) (s.coord i y))

lemma lowerProj_mem_maxK (g : s.lower K) (hg : g.val ∈ maxK n K) (i : ι) :
    s.lowerProj g i ∈ maxK (s.size i) K := by
  rw [lowerProj_def, contragredient_mem_maxK_iff]
  apply s.proj_mem_maxK
  rw [coe_lowerEquiv, contragredient_mem_maxK_iff]
  exact hg

lemma block_mem_maxK (a : ∀ i, MGL (s.size i) K) :
    s.block a ∈ maxK n K ↔ ∀ i, a i ∈ maxK (s.size i) K := by
  constructor
  · intro h
    simpa using s.proj_mem_maxK (s.blockP a) h
  · intro h
    obtain ⟨_, h0, hc⟩ := entry_criterion K
    refine (hc _).mpr fun i j ↦ ?_
    rw [← map_inv]
    obtain ⟨k, x, rfl⟩ := s.exists_coord i
    obtain ⟨l, y, rfl⟩ := s.exists_coord j
    by_cases hk : k = l
    · subst l
      rw [block_apply, block_apply]
      exact (hc _).mp (h k) x y
    · rw [block_apply_of_ne _ _ hk, block_apply_of_ne _ _ (Ne.symm hk)]
      exact h0

/-- At archimedean places a block-upper-triangular element of the standard maximal
compact already belongs to the Levi. -/
lemma block_proj_of_mem_maxK [IsArch K] (g : s.parabolic K) (hg : g.val ∈ maxK n K) :
    s.block (s.proj g) = g.val := by
  let := archRCLike K
  apply Units.ext
  ext i j
  obtain ⟨k, x, rfl⟩ := s.exists_coord i
  obtain ⟨l, y, rfl⟩ := s.exists_coord j
  rcases lt_trichotomy k l with h | rfl | h
  · rw [block_apply_of_ne _ _ h.ne]
    have hz : g.val⁻¹.val (s.coord l y) (s.coord k x) = 0 :=
      s.mem_parabolic.mp ((s.parabolic K).inv_mem g.prop) (by simpa)
    rwa [mem_maxK_iff_inv_apply.mp hg, star_eq_zero, eq_comm] at hz
  · exact s.block_apply ..
  · rw [block_apply_of_ne _ _ h.ne', s.mem_parabolic.mp g.prop (by simpa)]

lemma delta_of_mem_maxK {a : ∀ i, MGL (s.size i) K}
    (h : ∀ i, a i ∈ maxK (s.size i) K) : s.delta a = 1 := by
  simp [delta_apply, detNorm_of_mem_maxK (h _)]

lemma mul_block_mem_maxK {u : MGL n K} (hu : u ∈ s.unipotent K)
    (a : ∀ i, MGL (s.size i) K) :
    u * s.block a ∈ maxK n K ↔ u ∈ maxK n K ∧ ∀ i, a i ∈ maxK (s.size i) K := by
  constructor
  · intro h
    obtain ⟨hp, he⟩ := s.mem_unipotent_iff_exists.mp hu
    have hh := s.proj_mem_maxK (⟨u, hp⟩ * s.blockP a) (by
      rw [Subgroup.coe_mul, coe_blockP]; exact h)
    rw [map_mul, he, one_mul, proj_blockP] at hh
    exact ⟨((maxK n K).mul_mem_cancel_right ((s.block_mem_maxK a).mpr hh)).mp h, hh⟩
  · rintro ⟨h, ha⟩
    exact (maxK n K).mul_mem h ((s.block_mem_maxK a).mpr ha)

lemma eq_one_of_mem_maxK [IsArch K] {u : MGL n K} (hu : u ∈ s.unipotent K)
    (h : u ∈ maxK n K) : u = 1 := by
  obtain ⟨hp, he⟩ := s.mem_unipotent_iff_exists.mp hu
  have hh := (s.block_proj_of_mem_maxK ⟨u,hp⟩ h).symm
  rwa [he, map_one] at hh

end Blocks

namespace MGL

lemma norm_diagProj_of_mem_maxK (g : borel n K) (hg : g.val ∈ maxK n K) (i : Fin n) :
    ‖(diagProj g i : K)‖ = 1 :=
  norm_det_of_mem_maxK ((Blocks.ones n).proj_mem_maxK g hg i)

lemma mul_diag_mem_maxK {u : MGL n K} (hu : u ∈ unip n K) (a : Fin n → Kˣ) :
    u * diag a ∈ maxK n K ↔ u ∈ maxK n K ∧ (∀ i, ‖(a i : K)‖ = 1) := by
  constructor
  · intro h
    let v : borel n K := ⟨u, unip_le_borel hu⟩
    have he := (mem_unip_iff_diagProj v).mp hu
    have hh := norm_diagProj_of_mem_maxK (v * ⟨_, diag_mem_borel a⟩) (by exact h)
    simp only [map_mul, he, diagProj_diag, one_mul] at hh
    exact ⟨((maxK n K).mul_mem_cancel_right ((diag_mem_maxK a).mpr hh)).mp h, hh⟩
  · rintro ⟨h, ha⟩
    exact (maxK n K).mul_mem h ((diag_mem_maxK a).mpr ha)

end MGL
end OAI.NumberTheory.Langlands
