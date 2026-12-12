module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.OrderTheory
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.VectorField
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.LocalFrames

/-!
# Choosing the origin

We need any divisor D of positive degree m on a genus one field to be
linearly equivalent to m times a point. This lets us choose a cubic chart
with that point as origin. Instead of developing the group law and
surjectivity of multiplication, we use a Wronskian.

Take m linearly independent sections for D. We have a nowhere vanishing
regular vector field for taking derivatives. A change of local frame scales
the jet determinant by the m-th power, so it is a section for mD; as this
has positive degree, some local determinant vanishes in the residue field.
The resulting kernel gives a section vanishing to order at least m there,
as desired.

In genus zero the analogous statement follows immediately from RR, with
any point.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

open Finsupp (single)

open OAI.RingTheory.Derivation

variable [RiemannRochBounds] [IsCurve F] {m : ℕ} {D : Divisor F}

private theorem determinant_zero (T : Frame D) (hm : 0 < m) (hd : 0 < deg D) (w : F) :
    ∃ P : Place F, P.res ((T.u P)^m * w) = 0 := by
  obtain ⟨P, pos⟩ := exists_coeff_pos (D := m • D + divs w) (by
    rw [map_add, map_nsmul, deg_divs, add_zero, nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast hm) hd)
  refine ⟨P, ?_⟩
  rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, divs_apply] at pos
  by_contra ne
  obtain ⟨nz, ord⟩ := P.res_ne_zero_iff.mp ne
  obtain ⟨u0, w0⟩ := mul_ne_zero_iff.mp nz
  rw [P.ord_mul u0 w0, P.ord_pow, T.ord] at ord
  exact pos.ne' ord

private theorem wr_res (P : Place F) {δ : Derivation K F F}
    (h : Live δ P) (f : Fin m → F) (hf : ∀ j, P.Reg (f j)) :
    P.res (wr δ f) =
      (Matrix.of fun i j : Fin m => P.res (iteratedDerivation δ i (f j))).det := by
  let M := Matrix.of fun i j : Fin m =>
    (⟨iteratedDerivation δ i (f j), h.reg_iteratedDerivation (hf j) i⟩ : P.O)
  rw [show wr δ f = P.O.val M.det from (P.O.val.map_det M).symm]
  exact P.resHom.map_det M

private theorem kernel (P : Place F) {δ : Derivation K F F}
    (h : Live δ P) (f : Fin m → F) (hf : ∀ j, P.Reg (f j))
    (zero : P.res (wr δ f) = 0) :
    ∃ c : Fin m → K, c ≠ 0 ∧
      ∀ i < m, P.res (iteratedDerivation δ i (∑ j, c j • f j)) = 0 := by
  rw [wr_res P h f hf] at zero
  obtain ⟨c, ne, eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  refine ⟨c, ne, ?_⟩
  intro i hi
  have reg (j) := h.reg_iteratedDerivation (hf j) i
  rw [map_sum, P.res_sum]
  · have row : (∑ j, P.res (iteratedDerivation δ i (f j)) * c j) = 0 := congrFun eq ⟨i, hi⟩
    rw [← row]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, Algebra.smul_def, P.res_mul (P.reg_algebraMap _) (reg j),
      P.res_algebraMap, mul_comm]
  · intro j _
    rw [map_smul, Algebra.smul_def]
    exact P.reg_mul (P.reg_algebraMap _) (reg j)

private theorem move_live (hm : 0 < m) (hd : deg D = m)
    {δ : Derivation K F F} (live : ∀ P, Live δ P)
    (f : Fin m → space D) (li : LinearIndependent K f) :
    ∃ (P : Place F) (x : F), x ≠ 0 ∧ divs x + D = single P (m:ℤ) := by
  obtain ⟨T⟩ := Frame.exists_frame D
  obtain ⟨P, zero⟩ := determinant_zero T hm (by omega) (wr δ (fun j => (f j : F)))
  rw [← wr_scale] at zero
  obtain ⟨c, ne, jet⟩ := kernel P (live P) _ (fun j => T.reg P (f j).property) zero
  let x := ∑ j, c j • f j
  have x0 : (x : F) ≠ 0 := fun e =>
    ne (funext (Fintype.linearIndependent_iff.mp li c (Subtype.ext e)))
  refine ⟨P, x, x0, ?_⟩
  symm
  apply eq_of_le_of_deg_eq _ (by simp [hd])
  rw [single_le_divisor ((mem_space_divs x0).mp x.property), Finsupp.add_apply,
    divs_apply, add_comm, ← T.ord_mul P x0]
  apply (live P).vanishing (T.reg P x.property) (mul_ne_zero (T.ne P) x0)
  simpa only [x, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Finset.mul_sum, mul_smul_comm] using jet

/-- Move any divisor of positive degree to a multiple of a point. -/
public theorem move_to_point (hg : genus F ≤ 1) (hm : 0 < m) (hd : deg D = m) :
    ∃ (P : Place F) (x : F), x ≠ 0 ∧ divs x + D = single P (m:ℤ) := by
  rcases (show genus F = 0 ∨ genus F = 1 by omega) with h|h
  · obtain ⟨P⟩ := nonempty_place F
    obtain ⟨x, ne, le⟩ := exists_effective (D := D - single P (m:ℤ)) (by simp [hd, h])
    rw [← add_sub_assoc, sub_nonneg] at le
    exact ⟨P, x, ne, (eq_of_le_of_deg_eq le (by simp [hd])).symm⟩
  · obtain ⟨δ, live⟩ := exists_velocity h
    have le : m ≤ ell D := by have := rr_lower D; omega
    let e : Fin m ↪ Fin (ell D) := Fin.castLEEmb le
    exact move_live hm hd live _
      ((Module.finBasis K (space D)).linearIndependent.comp e e.injective)

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
