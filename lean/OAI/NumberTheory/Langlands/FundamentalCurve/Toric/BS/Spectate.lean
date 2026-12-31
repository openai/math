module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Support
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Route

/-!
# Spectator widening
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R]
open Link

namespace BS

variable (F F' : BS (B ⊗ᵣ A)) (G : BS (C ⊗ᵣ A))

@[simp] lemma sq_widen (C : Reg R) : (F.widen C).sq = F.sq := by
  simp [widen, sq_tensor]

@[simp] lemma sq_pad (C : Reg R) : (F.pad C).sq = F.sq := by simp [pad]

@[simp] lemma d_widen (C : Reg R) :
    (F.widen C).d (F'.widen C) = F.d F' := by rw [widen, widen, d_mv, d_tensR]

lemma d_pad (C : Reg R) :
    (F.pad C).d (F'.pad C) = F.d F' := by rw [pad, pad, d_mv, d_widen]

lemma scale_widen (C : Reg R) (r : ℝ) :
    (F.scale r).widen C = (F.widen C).scale r := by
  rw [widen, widen, ← mv_scale, tensor_scale, zero_scale]

lemma scale_pad (C : Reg R) (r : ℝ) :
    (F.scale r).pad C = (F.pad C).scale r := by
  rw [pad, pad, scale_widen, mv_scale]

lemma apart_comm : F.apart G = G.apart F := by
  rw [apart, apart, d_comm, pad, pad, ← d_mv (G.widen B) _ ((braid B C).after A)]
  rw [show (braid B C).after A = ((braid C B).after A).symm by cable, mv_symm]

lemma apart_nonneg : 0 ≤ F.apart G := d_nonneg ..

lemma apart_scale {r : ℝ} (hr : 0 ≤ r) :
    (F.scale r).apart (G.scale r) = r * F.apart G := by
  rw [apart, scale_pad, scale_widen, d_scale _ _ hr, apart]

lemma widen_widen (C D : Reg R) :
    F.widen (D ⊗ᵣ C) = ((F.widen C).widen D).mv ((assoc D C B).symm.after A) := by
  unfold widen
  rw [← tensor_zero_zero (A := D) (B := C), ← mv_before, ← mv_assoc]
  routing

lemma widen_mv_left (e : Link C D) :
    (F.widen C).mv ((e.after B).after A) = F.widen D := by
  unfold widen
  calc
    _ = (((0 : BS C) ⊗ₛ F).mv (e.after _)).mv (assoc D B A).symm := by routing
    _ = _ := by rw [mv_after, mv_zero]

lemma pad_mv (e : Link B C) (D : Reg R) :
    (F.mv (e.after A)).pad D = (F.pad D).mv ((e.after D).after A) := by
  unfold pad widen
  rw [← mv_before]
  routing

lemma apart_mv (e : Link B D) : (F.mv (e.after A)).apart G = F.apart G := by
  rw [apart, pad_mv, ← G.widen_mv_left e, d_mv, apart]

lemma widen_mv (e : Link B C) (D : Reg R) :
    (F.mv (e.after A)).widen D = (F.widen D).mv ((e.before D).after A) := by
  unfold widen
  rw [← mv_before]
  routing

lemma widen_pad (C D : Reg R) :
    (F.widen D).pad C =
      ((F.pad C).widen D).mv ((assoc D B C).symm.after A) := by
  have q := F.widen_mv_left (braid C D)
  rw [widen_widen, widen_widen] at q
  unfold pad
  rw [mv_eq, mv_eq] at q
  rw [q, widen_mv]
  routing


lemma apart_widen (D : Reg R) : (F.widen D).apart G = F.apart G := by
  rw [apart, widen_pad, widen_widen G, d_mv, d_widen, apart]

lemma apart_pad (D : Reg R) : (F.pad D).apart G = F.apart G := by
  rw [pad, apart_mv, apart_widen]

lemma apart_d : F.apart G ≤ F.d F' + F'.apart G := by
  rw [apart, apart, ← F.d_pad F' C]
  exact triangle ..

lemma apart_triangle (H : BS (D ⊗ᵣ A)) :
    F.apart H ≤ F.apart G + G.apart H := by
  rw [← F.apart_pad H C, ← G.apart_widen H B]
  exact (F.pad C).apart_d (G.widen B) H

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
