module

public import OAI.RepresentationTheory.Langlands.SCusp.DepthZero
import OAI.RepresentationTheory.Langlands.SCusp.Suction
import OAI.RepresentationTheory.Langlands.SCusp.Opposition.MatrixOpposition
import OAI.NumberTheory.Langlands.Blocks.Unipotent
import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.Contract

/-!
# Depth-zero cuspidality

Specialize `Suction` to the maximal compact with reduction modulo the
maximal ideal; verify the transport/contraction conditions used for
iteration there by explicit conjugation with a diagonal matrix.
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Cube

open NumberTheory.Langlands

open Filter Opposition Suction MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ} (s : Blocks n Bool)

private def port : Port (MGL n K) (maxK n K) (MGL n (resField K)) :=
  ⟨(maxK n K).subtype, residue n K, residue_surjective n K⟩

private lemma lift_upper (u : s.unipotent (resField K)) :
    ∃ g : maxK n K, g.val ∈ s.unipotent K ∧ residue n K g = u.val := by
  choose x hx using fun i => IsLocalRing.residue_surjective (s.unipotentEquiv u i)
  let y := s.unipotentEquiv.symm x
  refine ⟨integersEquiv n K y.val, s.map_mem_unipotent (integers K).subtype y.prop, ?_⟩
  let f := IsLocalRing.residue (integers K)
  change MGL.map f ((integersEquiv n K).symm _) = _
  rw [MulEquiv.symm_apply_apply]
  suffices s.unipotentMap f y = u from congrArg Subtype.val this
  apply s.unipotentEquiv.injective
  rw [s.unipotentEquiv_map, Equiv.apply_symm_apply]
  exact funext hx

private lemma entry (g : maxK n K) (i j : Fin n) :
    ((residue n K g).val - 1) i j = 0 ↔
      ‖(g.val.val - 1) i j‖ ≤ ‖(uniformizer K : K)‖ := by
  let y := (integersEquiv n K).symm g
  let f := IsLocalRing.residue (integers K)
  let x := (y.val - 1) i j
  have he : f x = ((residue n K g).val - 1) i j := by
    rw [Matrix.sub_apply, residue_apply]
    by_cases h : i = j <;> simp [x, y, f, Matrix.one_apply, h]
  have hk : (x : K) = (g.val.val - 1) i j := by
    by_cases h : i = j <;> simp [x, y, Matrix.one_apply, h]
  rw [← he, IsLocalRing.residue_eq_zero_iff, ← pow_one (IsLocalRing.maximalIdeal _),
    integers.mem_maximalIdeal_pow, Nat.cast_one, ← ord_uniformizer K, ord_le_ord, hk]

omit [LocalFld K] [IsUltrametricDist K] in
private lemma entry_twist (a : Fin n → Kˣ) (g : MGL n K) (i j : Fin n) :
    ‖(((diag a)⁻¹ * g * diag a).val - 1) i j‖ =
      (‖(a j : K)‖ / ‖(a i : K)‖) * ‖(g.val - 1) i j‖ := by
  have he : (diag a)⁻¹ * g * diag a = diag a⁻¹ * g * (diag a⁻¹)⁻¹ := by
    rw [map_inv, inv_inv]
  rw [he, Matrix.sub_apply, diag_conj_apply, Pi.inv_apply, Pi.inv_apply, inv_div_inv]
  by_cases h : i = j
  · subst i
    rw [div_self', Units.val_one, one_mul, div_self (norm_ne_zero_iff.mpr (a j).ne_zero),
      one_mul, Matrix.sub_apply]
  · simp [h]

private def shrink (i : Fin n) : Kˣ :=
  if s.idx i then 1 else uniformizer K

private lemma transport (g : maxK n K)
    (hg : InRect (column s true) (column s false) ((residue n K g).val - 1)) :
    ∃ k : maxK n K, k.val = (diag (shrink s))⁻¹ * g.val * diag (shrink s) ∧
      InRect (column s false) (column s true) ((residue n K k).val - 1) := by
  rw [inRect_column] at hg
  let q := ‖(uniformizer K : K)‖
  have hp : 0 < q := norm_pos_iff.mpr (uniformizer K).ne_zero
  have hl : q < 1 := norm_uniformizer_lt_one K
  let h := (diag (shrink s))⁻¹ * g.val * diag (shrink s)
  have hh (i j) : ‖(h.val - 1) i j‖ ≤ if s.idx i < s.idx j then 1 else q := by
    rw [entry_twist]
    rcases lt_trichotomy (s.idx i) (s.idx j) with hij | hij | hij
    · rw [ite_eq_left hij]
      obtain ⟨hi,hj⟩ := Bool.lt_iff.mp hij
      have hs := (entry g i j).mp (hg i j (by simp [hi]))
      simpa [shrink, hi, hj] using (inv_mul_le_iff₀ hp).mpr (show _ ≤ q * 1 by simpa using hs)
    · rw [ite_eq_right (not_lt_of_ge hij.ge)]
      have hs := (entry g i j).mp (hg i j (by simp [hij]))
      have he : shrink (K := K) s i = shrink s j := by simp [shrink, hij]
      rw [he, div_self (norm_ne_zero_iff.mpr (Units.ne_zero _)), one_mul]
      exact hs
    · rw [ite_eq_right hij.not_gt]
      obtain ⟨hj,hi⟩ := Bool.lt_iff.mp hij
      have hs : g.val ∈ congrK n K 0 := by simp
      simpa [shrink, hi, hj] using mul_le_mul_of_nonneg_left
        ((mem_congrK_norm.mp hs).2 i j) hp.le
  have hk : h ∈ maxK n K := by
    rw [← congrK_zero]
    apply mem_congrK_of_det
    · simpa [h] using (show ‖(det g.val : K)‖ = 1 from norm_det_of_mem_maxK g.prop)
    · intro i j; rw [pow_zero]
      exact (hh i j).trans (by split; exact le_rfl; exact hl.le)
  refine ⟨⟨h,hk⟩, rfl, (inRect_column ..).mpr fun i j hij => (entry ..).mpr ?_⟩
  simpa [Bool.lt_iff, hij] using hh i j

private lemma cubeWorks :
    Works port (column s false) (column s true) (s.unipotent K)
      (s.unipotent K ⊓ maxK n K) (diag (shrink s)) where
  regular := matrix_regular
  cut := column_cut s
  compact := (isCompact_maxK n K).inter_left s.isClosed_unipotent
  sees u hu := by
    refine ⟨⟨u,hu.2⟩, rfl, (inRect_column ..).mpr ?_⟩
    intro i j hij
    apply (entry ..).mpr
    have hle : s.idx j ≤ s.idx i := le_of_not_gt (mt Bool.lt_iff.mp hij)
    change ‖(u.val - 1) i j‖ ≤ _
    rw [Matrix.sub_apply, s.mem_unipotent.mp hu.1 hle, sub_self, norm_zero]
    exact norm_nonneg _
  lifts x hx := by
    have he := trans_val (hx.sq (column_cut s))
    have hu : trans x ∈ s.unipotent (resField K) := by
      rw [upper, he, add_sub_cancel_left]
      exact hx
    obtain ⟨g,hg,h⟩ := lift_upper s ⟨trans x, hu⟩
    refine ⟨g, ⟨hg,g.prop⟩, ?_⟩
    change (residue n K g).val - 1 = x
    rw [h, he, add_sub_cancel_left]
  contracts u hu := by
    let g : s.unipotent K := ⟨u,hu⟩
    obtain ⟨l,hl⟩ := s.contract_compact 0 (S := {g}) isCompact_singleton
    filter_upwards [eventually_ge_atTop l] with m hm
    rw [← map_pow]
    refine ⟨s.conj_mem_unipotent (s.diag_mem_parabolic _) hu,
      congrK_le_maxK (hl _ ?_ g rfl)⟩
    intro i j hij
    obtain ⟨hi,hj⟩ := Bool.lt_iff.mp hij
    simpa [shrink, hi, hj] using pow_le_pow_of_le_one (norm_nonneg _)
      (norm_uniformizer_lt_one K).le hm
  stable u hu := by
    have h0 : u ∈ congrK n K 0 := by simpa using hu.2
    refine ⟨s.conj_mem_unipotent (s.diag_mem_parabolic _) hu.1,
      congrK_le_maxK (s.contract_unipotent (l := 1) hu.1 h0 ?_)⟩
    intro i j hij
    obtain ⟨hi,hj⟩ := Bool.lt_iff.mp hij
    simp [shrink, hi, hj]
  transports := transport s

public theorem result : DepthZero where
  vanishing a b h ha hb _ hπ _ hk hu := by
    apply (cubeWorks (Blocks.bin a b h)).zero (hπ a b h ha hb) _ hu
    exact (port.mem _).mpr fun g hg => hk _ ((residue_eq_one g).mp hg)

end OAI.RepresentationTheory.Langlands.SCusp.Cube
