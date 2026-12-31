module

public import OAI.NumberTheory.Langlands.WD.SquareCriterion
import OAI.NumberTheory.Langlands.WD.PureBounds

/-!
# Proof and closure: square criterion

Follows P7. Instead of the two forms, uses the same two extreme
quotients via Clebsch–Gordan on the string decomposition after
Frobenius semisimplification (see TensorSpectra).
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open Extensions

open WeilDegree

variable {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W) {g : W} {w : ℝ} {m : ℕ} {x : k}

private theorem occurrence (hx : x ∈ (D.top m).roots g) (i : Fin (m+1)) :
    (q W : k) ^ (deg g * i.val) * x ^ 2 ∈ (D.tensor D).coinv.roots g := by
  rw [mem_roots_coinv_tensor_iff]
  refine ⟨m, m, ⟨i.val, by simpa using i.isLt⟩, ?_⟩
  rw [FRep.mem_roots_tateWeil_iff, FRep.roots_tensor, Multiset.mem_tensor]
  exact ⟨x, hx, x, hx, (sq _).symm⟩

private theorem integral (hg : 0 < deg g)
    (h : ∀ x ∈ (D.tensor D).coinv.roots g, IsIntegral ℤ x) :
    ∀ x ∈ D.r.roots g, IsIntegral ℤ x := by
  refine isIntegral_roots_of_top hg.le fun m x hx => ?_
  apply IsIntegral.of_pow (by decide : 0 < 2)
  apply h
  simpa using occurrence D hx 0

-- Remove a q factor from a bound.
omit [IsAlgClosed k] in
private theorem remove (z : ℤ) (a b : ℝ)
    (h : AllNormLe ((q W : k) ^ z * x) ((q W : ℝ) ^ a)) (he : b = -z + a) :
    AllNormLe x ((q W : ℝ) ^ b) := by
  have hz := ((hasAllNorm_natCast (k := k) (q W)).zpow z).inv.le
  have h' := hz.mul h
  rw [inv_mul_cancel_left₀ (zpow_ne_zero z (cast_q_ne_zero W))] at h'
  rw [he, Real.rpow_add (q_real_pos W), Real.rpow_neg (q_real_pos W).le, Real.rpow_intCast]
  exact h'

private theorem upper (h : D.SquareBound g w) (hx : x ∈ (D.top m).roots g) :
    AllNormLe x ((q W : ℝ) ^ (deg g * (w - m) / 2)) := by
  have hb : AllNormLe ((q W : k) ^ (deg g * m) * x ^ 2) _ :=
    h _ (occurrence D hx (Fin.last m))
  apply AllNormLe.of_pow (by decide : 0 < 2) (weightNorm_pos ..).le
  change AllNormLe _ (((q W : ℝ) ^ (deg g * (w - m) / 2)) ^ (2:ℕ))
  rw [← Real.rpow_mul_natCast (q_real_pos W).le]
  apply remove _ _ _ hb
  push_cast
  ring

private theorem dual_head (hx : x ∈ (D.top m).roots g) (b : ℤ) :
    (q W : k) ^ (deg g * (-m + b)) * x⁻¹ ∈ ((D.dual.tate b).top m).roots g := by
  rw [top_tate, ((D.top_dual m).tateWeil b).roots, FRep.tateWeil_tateWeil,
    FRep.mem_roots_tateWeil_iff, FRep.roots_dual, Multiset.mem_map]
  exact ⟨x, hx, rfl⟩

private theorem purity (b : ℤ) (hg : 0 < deg g)
    (h : D.SquareBound g w) (h' : (D.dual.tate b).SquareBound g (2 * b - w)) :
    D.Pure w := by
  refine (pureFor_iff_top' hg.ne').mpr fun m x hx => ?_
  have hn : x ≠ 0 := by rintro rfl; exact (D.top m).zero_notMem_roots _ hx
  refine hasAllNorm_of_le hn (upper D h hx) ?_
  rw [← Real.rpow_neg (q_real_pos W).le]
  refine remove _ _ _ (upper _ h' (dual_head D hx b)) ?_
  push_cast
  ring

public theorem squareCriterion : SquareCriterion where
  pure_of_squareBound D _ b := purity D b
  isIntegral_of_square D := integral D

end OAI.NumberTheory.Langlands.WD
