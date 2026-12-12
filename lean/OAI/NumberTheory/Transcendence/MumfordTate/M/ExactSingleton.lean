module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactPiece
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactPulled
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactNormalize
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSatellite

/-!
# Ready ribbon from one setup
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


variable {B : L.Base}

lemma spectrum_dual_nonpos {n : Type} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℚ[X]} (h : Canonical B N)
    (z : ℂ) (hz : z ∈ spectrum ℂ (complexRes (-Nᵀ))) : z.re ≤ 0 := by
  have d : evQ 0 (derivative B.line.d) = 1 := by
    rw [evQ_zero,B.d_eq_tail]
    simp [B.tailPoly_zero]
  have e : (-Nᵀ).map (evQ 0) = complexRes (-Nᵀ) := Matrix.ext fun _ _ => evQ_zero _
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff, ← e,
    Matrix.map_neg _ (map_neg _), transpose_map, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one] at hz
  rw [← neg_nonneg, ← Complex.neg_re]
  exact (h _ B.zero_mem (-z) (by
    rw [d, one_mul, neg_smul, sub_neg_eq_add, ← det_transpose, transpose_add,
      transpose_smul, transpose_one, add_comm, hz])).1

namespace Fort

variable [Native] {D : Fort B}

lemma Ok.low (h : D.Ok) (m : Monodromy) :
    Low ((stretch D.S : ℚ) • cuspRes (-D.matrixᵀ)) := by
  have e : stretch D.S = (2 * Fintype.card D.S.indices).factorial := by
    simp [stretch, Setup.indices, Setup.U, Setup.F, Setup.T, add_assoc]
  rw [e]
  exact low_scaled (m.clears h.star_travels h.star_runs)
    (spectrum_dual_nonpos (Native.facts h).canonical)

lemma Ok.singleton (h : D.Ok) (m : Monodromy) {η}
    (H : D.S.P.Complete D.A (tau⁻¹ ^ D.S.r) η) :
    ∃ R, Ribbon.Ready R H.core.P ∧ R.toFront = piece D.S D.h := by
  let R := Piece.raw H (-D.matrixᵀ)
  have s : Sync R.E D.star (matInr _ _ _) (matInr _ _ _) :=
    Piece.sync H _ (fun _ => rfl)
  have r : R.Shape H.core.P := Piece.shape H _ (fun _ => rfl) h.star_runs
  refine (D.h.shape r).normalize ?_ ?_
  · refine ⟨fun _ => D, fun _ => ⟨matInr _ _ _, matInr _ _ _⟩,
      fun _ => h, fun _ x => ?_, SplitMany.unit.mpr
        ⟨⟨_,_⟩, matSnd_mul_matInr, matSnd_mul_matInr⟩, fun _ => ?_⟩
    · have t := s (D.h.route x)
      simp only [map_matInr] at t ⊢
      exact t
    · rw [← mulVec_transpose, transpose_matInr, matSnd_mulVec]
      rfl
  · dsimp only [Power.ribbon]
    rw [Power.cuspRes_finiteMatrix]
    exact (h.low m).sub
      (by rw [Matrix.smul_mul, Matrix.mul_smul, s.residue r.runs h.star_runs]) matSnd_mul_matInr

end Fort
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
