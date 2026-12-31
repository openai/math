module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift.Funded
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Season
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Device.SeeFresh
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift.Static
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Spectate
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Cell
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Steer
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Admit.AdmitBasic

/-!
# Every admitted output is financed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R] {ι : Type} {W Q Z : Reg R} {v : R.Place} {T : ℝ}

namespace Shift
open Link BS
variable (d : Shift ι A W)
variable {rel : ι → ι → Prop} [Fintype ι] [Nonempty ι]
  {w : Wheel ι Z} {S : Cell rel A} {a ε : ℝ}
variable {d} (h : d.Funded w v T S a ε) (k : w.Season v T)

omit [Fintype ι] [Nonempty ι] in
private lemma Static.ink {F : BS (B ⊗ᵣ A)} (s : d.Static F) (i : ι) :
    (d.shot i).see F = (ending (refl _)).see F + (0 ⊗ₛ d.ink i) := by
  simpa only [tensor_zero_zero, add_zero, Shot.tensor_see] using
    ((d.see_add F ((0 : BS B) ⊗ₛ 0) i).trans (by rw [s i, Shot.tensor_see]; rfl) :
      _ = (ending (refl _)).see F + (0 ⊗ₛ d.ink i))

private lemma apply_fresh (w : Wheel ι Z) (x : ι → BS A) (C B : Reg R) :
    (w.steer (fun i => (0 : BS (C ⊗ᵣ B)) ⊗ₛ x i)).mv (Device.fresh ..) =
      0 ⊗ₛ 0 ⊗ₛ w.steer x := by
  rw [w.steer_left, Device.fresh, mv_seq,
    ← swL_symm (A := C ⊗ᵣ B), mv_symm, ← mv_assoc, tensor_zero_zero]

include h k in
private lemma seed (D : Device R rel) (Y : Fleet rel B) {r : ℝ} (hr : 0 < r) :
    d.Static ((D.emit S r Y).scale a) ∧
    d.fee w v T ((D.emit S r Y).scale a) = d.invoice w v T D (S.x.scale r) Y (a/r) := by
  have s : d.Static ((D.emit S r Y).scale a) := fun i =>
    (D.at_zero S Y hr h.nonneg _ (h.fixes i)).symm.trans
      (D.at_zero S Y hr h.nonneg _ (fun _ => mv_refl _))
  refine ⟨s, ?_⟩
  simp only [fee, Wheel.cost, invoice]
  rw [← k.kit.mv _ (Device.fresh ..), D.fresh_see S Y Z hr h.nonneg W,
    funext s.ink, w.steer_add, w.steer_const, mv_add, apply_fresh]

variable [Excess R] [v.canSpec.Good]
include h k

lemma Funded.admit (g : S.Legal)
    {F : BS (B ⊗ᵣ A)} (u : Admit h.bank S F) :
    d.Static (F.scale a) ∧ d.fee w v T (F.scale a) ≤ ε := by
  induction u with
  | @seed B l z t r Y D ok hr box lo hi =>
    obtain ⟨s,j⟩ := seed h k D Y hr
    refine ⟨s, j.trans_le ?_⟩
    apply ok r hr lo (by linarith [box.nonneg])
    exact box.mono (by linarith [mul_nonneg hr.le g.box.nonneg])
  | mix u₁ u₂ t p q =>
    rw [mix_scale]
    refine ⟨fun i => ?_, ?_⟩
    · rw [Shot.mix_see _ _ _ t, Shot.mix_see _ _ _ t, p.1, q.1]
    · simp only [fee, Shot.mix_see _ _ _ t]
      refine k.mix (fun i => ?_) t p.2 q.2
      exact k.joint_stereo (u₁.free.scale _) (u₂.free.scale _) _ _
  | widen _ C p =>
    rw [← scale_widen]
    refine ⟨fun i => ?_, ?_⟩
    · rw [Shot.widen_see, Shot.widen_see, p.1]
    · simp only [fee, Shot.widen_see]
      simp only [widen, k.mv, k.pad]
      exact p.2
  | move _ e p =>
    rw [← mv_scale]
    refine ⟨fun i => ?_, ?_⟩
    · rw [Shot.mv_see, Shot.mv_see, p.1]
    · simp only [fee, Shot.mv_see, k.mv]
      exact p.2

end Shift
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
