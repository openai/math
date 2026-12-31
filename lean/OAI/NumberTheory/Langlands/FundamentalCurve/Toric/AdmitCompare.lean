module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot.SeeEmit
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DeviceCalls
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRoof

/-!
# Cost comparison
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
variable {Z : Reg R} [Fintype ι] [Nonempty ι]
  {κ : Type} [Fintype κ] [Nonempty κ]
open Link BS
open scoped BigOperators

private lemma seed_call (g : Shot A Z) (f : κ → Shot A Z) (ok : g.Ok)
    (oks : ∀ j, (f j).Ok)
    (d : Device R rel) (S : Cell rel A) (Y : Fleet rel B) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    (g.see (d.emit S r Y)).call (roof (fun j => (f j).see (d.emit S r Y))) t ≤
      𝔼 i, (g.view (S.x i)).call (roof (fun j => (f j).view (S.x i))) t := by
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [← call_scale _ _ hr.le, roof_scale _ hr.le, g.see_emit ok d S Y hr]
  simp_rw [fun j => (f j).see_emit (oks j) d S Y hr]
  let X j := Y.tensor (((f j).fleet (oks j) S.x).scale r)
  rw [← mv_roof _ (fun j => d.put (X j)), call_mv]
  refine (d.call_roof _ X _).trans_eq ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun i _ => ?_
  simp only [X, Fleet.tensor_apply, Fleet.scale_apply, Shot.fleet_apply]
  rw [← tensor_roof, call_tensor, ← roof_scale _ hr.le, call_scale _ _ hr.le]

lemma Admit.call {F : BS (B ⊗ᵣ A)} (g : Shot A Z) (f : κ → Shot A Z)
    (a : Admit p S F) (ok : g.Ok) (oks : ∀ j, (f j).Ok) (t : ℝ) :
    (g.see F).call (roof (fun j => (f j).see F)) t ≤
      𝔼 i, (g.view (S.x i)).call (roof (fun j => (f j).view (S.x i))) t := by
  induction a with
  | seed _ hr => exact seed_call _ _ ok oks _ _ _ hr _
  | @mix B F G u _ _ h i j =>
    simp_rw [Shot.mix_see _ _ _ h]
    refine (BS.call_mono _ (roof_mix_le (fun k => (f k).see F)
      (fun k => (f k).see G) _) _).trans ?_
    refine (call_mix _ _ _ _ h _).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left i (sub_nonneg.mpr h.2))
      (mul_le_mul_of_nonneg_left j h.1)).trans_eq ?_
    ring
  | @widen B F _ C i =>
    simp_rw [Shot.widen_see]
    unfold BS.widen
    rw [← mv_roof, call_mv, ← tensor_roof, call_tensor]
    exact i
  | move _ _ i =>
    simp_rw [Shot.mv_see]
    rw [← mv_roof, call_mv]
    exact i

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
