module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Cell
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Device
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep

/-!
# Properties of admissible outputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}

namespace Admit

variable {F G : BS (B ⊗ᵣ A)}

lemma free (a : Admit p S F) : F.Free := by
  induction a with
  | seed => exact ((Device.put_free _ _).scale _).mv _
  | mix _ _ _ i j => exact i.mix j _
  | widen _ _ i => exact (BS.free_zero.tensor i).mv _
  | move _ _ i => exact i.mv _

lemma mid (a : Admit p S F) (b : Admit p S G) : Admit p S (F.mid G) :=
  mix a b (by constructor <;> norm_num)

open scoped BigOperators in
lemma mean [Fintype ι] (a : Admit p S F) (legal : S.Legal) :
    F.mean = 0 := by
  induction a with
  | seed _ r y _ _ =>
    rw [Device.emit, BS.mean_mv, BS.mean_scale _ (inv_pos.mpr r).le, Device.put_mean]
    simp_rw [(y.tensor (legal.box.scale r.le)).center]; simp
  | mix _ _ ht i j => rw [BS.mean_mix _ _ ht, i, j]; ring
  | widen _ _ i =>
    rw [BS.widen, BS.mean_mv, BS.mean_tensor, i, BS.mean_zero, add_zero]
  | move _ _ i => rw [BS.mean_mv, i]

lemma scale (a : Admit p S F) {c : ℝ} (hc : 0 < c) :
    Admit p (S.scale c) (F.scale c) := by
  induction a with
  | @seed B l u t r Y d ok hr y lo hi =>
    have hp := div_pos hr hc
    have q : r/c*c = r := div_mul_cancel₀ _ hc.ne'
    have lo' : l ≤ (r/c) * (S.scale c).lo := by
      simpa only [Cell.scale, ite_eq_left hc, ← mul_assoc, q]
    have hi' : t + (r/c) * (S.scale c).hi ≤ u := by
      simpa only [Cell.scale, ite_eq_left hc, ← mul_assoc, q]
    rw [show (d.emit S r Y).scale c = d.emit (S.scale c) (r/c) Y from ?_]
    · exact seed ok hp y lo' hi'
    rw [Device.emit, Device.emit, ← BS.mv_scale, BS.scale_scale _ (inv_pos.mpr hr).le hc.le,
      show (S.scale c).x = S.x.scale c by rfl, Fleet.scale_scale _ hc.le hp.le,
      q, inv_div, div_eq_mul_inv]
  | mix _ _ h i j => rw [BS.mix_scale]; exact mix i j h
  | widen _ _ i =>
    rw [BS.widen, ← BS.mv_scale, BS.tensor_scale, BS.zero_scale]
    exact i.widen _
  | move _ _ i => rw [← BS.mv_scale]; exact i.move _

lemma unscale {c : ℝ} (a : Admit p (S.scale c) F) (hc : 0 < c) :
    Admit p S (F.scale c⁻¹) := by
  have := a.scale (inv_pos.mpr hc)
  rwa [Cell.scale_inv_scale _ hc] at this

end Admit
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
