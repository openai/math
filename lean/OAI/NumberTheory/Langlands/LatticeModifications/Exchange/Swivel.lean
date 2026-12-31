module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Pin

/-!
# Balanced crossing gauge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Gauge (matrix)

section

variable {n : ℕ} {E R : Type} [CommRing R]

lemma zoom_commute (σ : E → Rˣ) (g : Gauge n E R) :
    Commute (zoom σ) g :=
  funext fun e => Units.ext (Matrix.scalar_comm (σ e).val (fun _ => .all ..) (matrix g e))

lemma zoom_det (σ : E → Rˣ) (e : E) :
    (matrix (zoom σ : Gauge n E R) e).det = (σ e).val ^ n := by
  change (Matrix.scalar (Fin n) _).det = _
  simp [Matrix.scalar_apply]

lemma zoom_inv (σ : E → Rˣ) :
    (zoom σ : Gauge n E R)⁻¹ = zoom (fun e => (σ e)⁻¹) := rfl

lemma det_cancel (g h : Gauge n E R) (e : E) (he : (matrix g e).det = (matrix h e).det) :
    (matrix (g * h⁻¹) e).det = 1 := by
  rw [map_mul,Pi.mul_apply,Matrix.det_mul, he, ← Matrix.det_mul]
  change ((matrix h * matrix h⁻¹) e).det = 1
  rw [← map_mul,mul_inv_cancel,map_one,Pi.one_apply,Matrix.det_one]

end


open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {x y : Step n E} {γ α : Tag p K}
  {X Y Z Y' : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}


namespace MerPin

variable {L : ℝ} (π : MerPin x γ α L)

def swivel : Gauge n E B :=
  x.shrinkUnit π.value * (zoom π.scale)⁻¹

lemma swivel_balanced : π.swivel.Balanced := by
  have he (e : E) : (matrix (x.shrinkUnit π.value) e).det =
      (matrix (zoom π.scale : Gauge n E B) e).det := by
    rw [zoom_det,Step.matrix_shrinkUnit,Step.det_shrink]
    exact congrArg Units.val (π.pow e).symm

  exact ⟨fun e => by rw [swivel,det_cancel _ _ _ (he e),norm_one],
    fun e => by rw [swivel,mul_inv_rev,inv_inv,det_cancel _ _ _ (he e).symm,norm_one]⟩

private lemma dual_bound {u : Bˣ} (hu : Real.exp (-L) ≤ ‖u.val‖) :
    ‖(u⁻¹).val‖ ≤ Real.exp L := by
  rw [← mul_le_mul_iff_left₀ ((Real.exp_pos _).trans_le hu), ← norm_mul,
    Units.inv_mul, norm_one]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at hu
  rwa [mul_comm]

lemma swivel_clean : π.swivel.Clean (2*L) := by
  have hL : 1 ≤ Real.exp L :=
    Real.one_le_exp_iff.mpr (neg_nonpos.mp (Real.exp_le_one_iff.mp (π.le'.trans π.le)))
  have hs (u : Bˣ) (hu : ‖u.val‖ ≤ Real.exp L) :
      (matrix (x.shrinkUnit u)).Pole L := by
    intro e i j
    rw [Step.matrix_shrinkUnit,Step.shrink,Matrix.diagonal_apply]
    split
    · split
      · exact hu
      · simpa using hL
    · rw [norm_zero]; positivity
  have hz (σ : E → Bˣ) (hσ : ∀ e, ‖(σ e).val‖ ≤ Real.exp L) :
      (matrix (zoom σ : Gauge n E B)).Pole L := by
    intro e i j
    change ‖Matrix.scalar _ (σ e).val i j‖ ≤ _
    rw [Matrix.scalar_apply,Matrix.diagonal_apply]
    split
    · exact hσ e
    · rw [norm_zero]; positivity
  rw [two_mul]
  refine ⟨π.swivel_balanced, Gauge.Pole.mul ⟨hs _ (π.le.trans hL),?_⟩
    (Gauge.Pole.inv ⟨hz _ (fun e => (π.scale_bounds e).2.trans hL),?_⟩)⟩
  · rw [← map_inv]
    exact hs _ (dual_bound π.le')
  · rw [zoom_inv]
    exact hz _ (fun e => dual_bound (π.scale_bounds e).1)

lemma outer_fwd (g : Gauge n E B) :
    outerA x π.value g π.scale = π.swivel * g := by
  rw [outerA,swivel,mul_assoc,mul_assoc,(zoom_commute _ g).inv_left.eq]

lemma outer_rev (g : Gauge n E B) :
    outerC x π.value g π.scale = g * π.swivel := by
  rw [outerC,swivel,mul_assoc,(zoom_commute ..).inv_left.eq,mul_assoc]

end MerPin
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
