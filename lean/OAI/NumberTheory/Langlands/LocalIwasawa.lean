module

public import OAI.NumberTheory.Langlands.MaxKBlocks

import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.MGL.Elimination
import OAI.NumberTheory.Langlands.MGL.Unitary
import OAI.NumberTheory.Langlands.RCLike
import OAI.LinearAlgebra.Langlands.QR

/-!
# Iwasawa decomposition over a local field

`MGL.iwasawa` uses the upper triangular Borel, `Blocks.iwasawa` an upper parabolic.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Matrix

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

namespace MGL

open LinearAlgebra.Langlands

lemma iwasawa_borel (g : MGL n K) :
    ∃ (b : borel n K) (k : maxK n K), g = b.val * k.val := by
  rcases LocalFld.dichotomy K with h | h
  · let := archRCLike K
    obtain ⟨U, Q, e, hU, hu, hQ⟩ := exists_RowQR_upper
      ((Matrix.linearIndependent_rows_iff_isUnit).mpr g.isUnit)
    let k : MGL n K := ⟨Q, Qᴴ, hQ, mul_eq_one_comm.mp hQ⟩
    exact ⟨⟨hu.unit, mem_borel.mpr hU⟩, ⟨k, mem_maxK_iff_unitary.mpr hQ⟩, Units.ext e⟩
  · exact iwasawa_borel_ultra g

lemma iwasawa (g : MGL n K) :
    ∃ (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K),
      g = u.val * diag a * k.val := by
  obtain ⟨b, k, rfl⟩ := iwasawa_borel g
  exact ⟨unipPart b, diagProj b, k, by rw [unipPart_mul_diag]⟩

lemma iwasawa_norm {u u' : unip n K} {a a' : Fin n → Kˣ} {k k' : maxK n K}
    (h : u.val * diag a * k.val = u'.val * diag a' * k'.val) (i : Fin n) :
    ‖(a i : K)‖ = ‖(a' i : K)‖ := by
  let b := borelEquiv.symm (u, a)
  let b' := borelEquiv.symm (u', a')
  have e : diagProj b = a := congrArg Prod.snd (borelEquiv.apply_symm_apply _)
  have e' : diagProj b' = a' := congrArg Prod.snd (borelEquiv.apply_symm_apply _)
  rw [← coe_borelEquiv_symm (u, a), ← coe_borelEquiv_symm (u', a')] at h
  have hc : (b'⁻¹ * b).val ∈ maxK n K := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, show b.val = b'.val * k'.val * k.val⁻¹
      from eq_mul_inv_iff_mul_eq.mpr h, ← mul_assoc, inv_mul_cancel_left]
    exact (maxK n K).mul_mem k'.prop ((maxK n K).inv_mem k.prop)
  have hh := norm_diagProj_of_mem_maxK _ hc i
  rw [map_mul, map_inv, e, e'] at hh
  simpa [← div_eq_inv_mul, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (a' i).ne_zero)] using hh

end MGL

namespace Blocks

open MGL

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

lemma iwasawa (g : MGL n K) :
    ∃ (p : s.parabolic K) (k : maxK n K), g = p.val * k.val := by
  obtain ⟨b, k, rfl⟩ := iwasawa_borel g
  exact ⟨⟨b.val, s.borel_le_parabolic b.prop⟩, k, rfl⟩

lemma iwasawa_block (g : MGL n K) :
    ∃ (u : s.unipotent K) (a : ∀ i, MGL (s.size i) K) (k : maxK n K),
      g = u.val * s.block a * k.val := by
  obtain ⟨p, k, rfl⟩ := s.iwasawa g
  exact ⟨s.unipotentPart p, s.proj p, k, by rw [unipotentPart_mul_block]⟩

lemma iwasawa_lower (g : MGL n K) :
    ∃ (p : s.lower K) (k : maxK n K), g = p.val * k.val := by
  obtain ⟨p, k, h⟩ := s.iwasawa (contragredient g)
  refine ⟨s.lowerEquiv.symm p, ⟨_, contragredient_mem_maxK k.prop⟩, ?_⟩
  simpa only [map_mul, contragredient_contragredient, coe_lowerEquiv_symm] using
    congrArg contragredient h

end Blocks
end OAI.NumberTheory.Langlands
