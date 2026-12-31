module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.TileReg
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Complete

/-!
# Paint reformulation and compatibility

Modulo the second tag, existence of paint means the determinant
of the indicated transition block is associated to the Teichmüller
lift of the dye. Compatibility follows by cancellation there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open AG
open _root_.WittVector (constantCoeff teichmuller)

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
local notation "W" => WittVector p R
local notation "pW" => (p : W)
variable {n : ℕ} {E : Type} {x y : Step n E} {T : Tile p R}
open Gauge (matrix)
open Step

namespace Tile

variable (T)

omit [ZeroCast R p] [PerfectRing R p] in
abbrev bath := W ⧸ Ideal.span {T.α}

abbrev rinse : W →+* T.bath := Ideal.Quotient.mk _

def stain : R →* T.bath := T.rinse.toMonoidHom.comp (teichmuller p)

section
omit [ZeroCast R p] [PerfectRing R p]

lemma stain_def (a) : T.stain a = T.rinse (teichmuller p a) := rfl

lemma rinse_zero (a) : T.rinse a = 0 ↔ T.α ∣ a := by
  rw [rinse, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma rinse_eq {a b} : T.rinse a = T.rinse b ↔ T.α ∣ a - b := by
  rw [← T.rinse_zero, map_sub, sub_eq_zero]

lemma rinse_α : T.rinse T.α = 0 := (T.rinse_zero _).mpr dvd_rfl

lemma rinse_γ :
    T.rinse T.γ = T.stain T.t * T.rinse (T.ea - T.eg) := by
  rw [stain_def, ← map_mul, T.rinse_eq]
  rw [γ, mul_sub, sub_sub_sub_cancel_right]; exact dvd_refl _

end

end Tile

lemma left_reg {A : Type} [CommRing A] {a b : A} (h : IsRegular (a * b)) : IsRegular a := by
  rw [Commute.isRegular_iff (fun _ => mul_comm _ _)]
  rw [mul_comm] at h
  intro x z hx
  apply h.left
  beta_reduce at *
  rw [mul_assoc, hx, mul_assoc]

lemma Tile.Good.stain_t (good : T.Good) : IsRegular (T.stain T.t) :=
  good.teichPair.quot_regular

lemma Tile.Good.stain_dye (good : T.Good)
    {u v} (h : T.t = u*v) (e : E) (hi : Bool) :
    IsRegular (T.stain (dye x y T.t u v e hi)) := by
  have ht := good.stain_t
  have huv := ht
  rw [h, map_mul] at huv
  have hu := left_reg huv
  rw [mul_comm] at huv
  have hv := left_reg huv
  unfold dye
  dsimp only
  split_ifs
  · exact hv
  · exact hu
  · rw [map_one]; exact isRegular_one
  · rw [map_mul, map_pow]; exact (ht.pow _).mul hu
  · rw [map_mul, map_pow]; exact (ht.pow _).mul hv
  · rw [map_one]; exact isRegular_one
  · rw [map_pow]; exact ht.pow _

section
omit [ZeroCast R p] [PerfectRing R p]

lemma Paint.rinse {d u v e hi z} (h : Paint x y T d u v e hi z) :
    T.rinse (y.block e hi (d.K x T.γ)).det = T.stain (dye x y T.t u v e hi) * T.rinse z := by
  rw [Tile.stain_def, ← map_mul]
  exact (T.rinse_eq).mpr h.factor

lemma paint_of_assoc {d : Square n E W} {u v e hi}
    (ha : Associated (T.stain (dye x y T.t u v e hi))
      (T.rinse (y.block e hi (d.K x T.γ)).det)) :
    ∃ z, Paint x y T d u v e hi z := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨z, hz⟩ : ∃ z, T.rinse z = b.val := Ideal.Quotient.mk_surjective _
  obtain ⟨w, hw⟩ : ∃ w, T.rinse w = b⁻¹.val := Ideal.Quotient.mk_surjective _
  refine ⟨z, ?_, w, ?_⟩
  · rw [← T.rinse_eq, map_mul, hz]
    exact hb.symm
  · rw [← T.rinse_eq, map_mul, hz, hw, map_one, Units.mul_inv]
end

theorem compatiblePaint : CompatiblePaint := by
  intro p n E R _ _ _ _ x y T good d d' P Q U V hd hd' coh u v u' v' ht e hi z z' r hp hp' eq
  rw [← T.rinse_eq, map_mul, map_mul, map_mul, ← T.stain_def]
  have det := congrArg (fun M => T.rinse (y.block e hi M).det) coh.K
  rw [U.across.map_det_block_mul (hd.across good.reg_α) T.rinse_α,
    (hd'.across good.reg_α).map_det_block_mul Q.across T.rinse_α,
    hp.rinse, hp'.rinse, eq, map_mul] at det
  apply (good.stain_dye (x := x) (y := y) ht e hi).left
  beta_reduce
  rw [mul_left_comm, ← mul_assoc _ (T.stain r),
      mul_comm (T.stain _) (T.stain r), det, mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
