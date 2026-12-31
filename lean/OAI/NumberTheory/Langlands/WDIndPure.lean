module

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import OAI.NumberTheory.Langlands.WD.WDInd
public import OAI.NumberTheory.Langlands.WDPurity
import OAI.NumberTheory.Langlands.WD.WDIndString
import OAI.NumberTheory.Langlands.WD.WDIndFss
import OAI.NumberTheory.Langlands.WD.WDIndBasic
import OAI.NumberTheory.Langlands.WD.PureOps

/-!
# Purity and induction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Function WeilDegree

variable {k W : Type} [Field k] [IsAlgClosed k] [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  {s : Scale k} {w : ℝ}

namespace FRep

variable {X : FRep k W}
    {f : W →* W'} [f.range.FiniteIndex] (hf : Compatible f) (ho : IsOpenMap f)

include hf

theorem Weighs.ind (h : X.Weighs s w) (hx : X.OpenKer) : (X.ind f).Weighs s w := by
  intro z hz
  rw [roots, charpoly, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  obtain ⟨g, hg⟩ : ∃ g, X.indEval f g v ≠ 0 := by
    by_contra! H
    exact hv.2 (ind_ext fun g => by rw [H, map_zero])
  obtain ⟨n, hn, _, y, he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := f.range) Subgroup.FiniteIndex.index_ne_zero (g * frob W' * g⁻¹)
  rw [conj_pow] at he
  have hr : z ^ n ∈ X.roots y := by
    rw [roots, charpoly, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, hg⟩
    rw [← indEval_mul, he, inv_mul_cancel_right, ← indEval_ρ, map_pow, hv.pow_apply, map_smul]
  have hd : deg (f y) = n := by simp [he]
  have hh : s.hasNorm (z ^ n) (weightNorm W (deg y * w)) := h.hasNorm hx hr
  rw [hf.weightNorm_deg, hd, Int.cast_natCast, weightNorm_natCast_mul] at hh
  exact s.of_pow hn (weightNorm_pos W' w).le hh

include ho in
theorem weighs_ind (hx : X.OpenKer) (hi : Injective f) :
    (X.ind f).Weighs s w ↔ X.Weighs s w := by
  refine ⟨fun h z hz => ?_, fun h => h.ind hf hx⟩
  apply h.comp (hx.ind f ho) hf z
  exact Multiset.mem_of_le ((X.indCounit f).roots_le_of_surjective (X.indEval_surjective hi _) _) hz

end FRep

namespace WD

variable [CharZero k] (D : WD k W)
    (f : W →* W') [f.range.FiniteIndex] (hf : Compatible f) (ho : IsOpenMap f)

theorem pureFor_ind (hi : Injective f) :
    (D.ind f hf ho).PureFor s w ↔ D.PureFor s w := by
  obtain ⟨n, hn⟩ := D.fss.nilpotent
  have e := D.split_fss.iso_model hn
  rw [← pureFor_fss (A := D), ← pureFor_fss (A := D.ind f hf ho),
    (D.fss_ind f hf ho hi).pureFor_iff, e.pureFor_iff, (e.ind f hf ho).pureFor_iff]
  unfold model
  rw [(ind_pi ..).pureFor_iff, pureFor_pi, pureFor_pi]
  apply forall_congr'
  intro i
  rw [(ind_string ..).pureFor_iff, pureFor_string, pureFor_string,
    FRep.weighs_ind hf ho (D.fss.openKer_top _) hi]

theorem PureFor.ind {D : WD k W} (hi : Injective f) (hd : D.PureFor s w) :
    (D.ind f hf ho).PureFor s w :=
  (D.pureFor_ind f hf ho hi).mpr hd

end WD
end OAI.NumberTheory.Langlands
