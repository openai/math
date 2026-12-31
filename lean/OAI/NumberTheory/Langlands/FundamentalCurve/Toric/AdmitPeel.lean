module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AdmitAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Device
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Cell
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Route

/-!
# Peeling off one register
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

open Link BS

private lemma widen_peel (e : Link C (A ⊗ᵣ B)) (F : BS (D ⊗ᵣ C)) (E : Reg R) :
    (F.widen E).mv (e.before (E ⊗ᵣ D) ≫ᵢ (assoc ..).symm) =
      ((F.mv (e.before D ≫ᵢ (assoc ..).symm)).widen E).mv ((assoc E D A).symm.after B) := by
  rw [widen, widen, ← mv_before]
  routing

private lemma emit_peel {U : Cell rel C} {T : Cell rel B}
    (e : Link C (A ⊗ᵣ B)) (x : U.x.mv e = S.x.tensor T.x)
    (d : Device R rel) (Y : Fleet rel D) (r : ℝ) :
    (d.emit U r Y).mv (e.before (d.aux ⊗ᵣ D) ≫ᵢ (assoc ..).symm) =
      (d.emit T r (Y.tensor (S.x.scale r))).mv ((assoc d.aux D A).symm.after B) := by
  have z :
      (Y.tensor (U.x.scale r)).mv (e.before D ≫ᵢ (assoc ..).symm) =
        (Y.tensor (S.x.scale r)).tensor (T.x.scale r) := by
    apply Fleet.ext
    intro i
    simp only [Fleet.mv_apply, Fleet.tensor_apply, Fleet.scale_apply]
    have h := congrArg (fun Z : Fleet rel _ => Z i) x
    simp only [Fleet.mv_apply, Fleet.tensor_apply] at h
    rw [mv_seq, mv_before, mv_scale, h, tensor_scale, mv_unassoc]
  rw [Device.emit, Device.emit, ← z, ← d.mv_put, ← mv_scale]
  routing

namespace Admit

variable {U : Cell rel C} {T : Cell rel B}

/-- After extracting the cell B at right, absorb A into the spectator. -/
private lemma peel (e : Link C (A ⊗ᵣ B)) (S : Cell rel A) (s : S.Legal)
    (x : U.x.mv e = S.x.tensor T.x)
    (L : U.lo ≤ T.lo) (H : S.hi + T.hi ≤ U.hi)
    {F : BS (D ⊗ᵣ C)} (a : Admit p U F) :
    Admit p T (F.mv (e.before D ≫ᵢ (assoc ..).symm)) := by
  induction a with
  | @seed D l u t r Y d ok hr y lo hi =>
    rw [emit_peel _ x]
    have h := y.tensor (s.box.scale hr.le)
    apply Admit.move
    refine seed ok hr h (lo.trans (mul_le_mul_of_nonneg_left L hr.le)) ?_
    rw [add_assoc, ← mul_add]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left H hr.le)).trans hi
  | mix _ _ h i j => rw [mv_mix]; exact mix i j h
  | widen _ E i => rw [widen_peel]; exact (i.widen E).move _
  | @move D E F _ g i =>
    have t := i.move (g.after A)
    rw [show (F.mv (e.before D ≫ᵢ (assoc ..).symm)).mv ((g.after A).after B) =
      (F.mv (g.after C)).mv (e.before E ≫ᵢ (assoc ..).symm) by routing] at t
    exact t

lemma fst (t : T.Legal) {F : BS (C ⊗ᵣ A ⊗ᵣ B)}
    (a : Admit p (S.tensor T) F) : Admit p S F.fst := by
  refine peel (braid ..) T t ?_ (min_le_left ..) (add_comm ..).le a
  exact Fleet.ext fun i => mv_braid (S.x i) (T.x i)

lemma snd (s : S.Legal) {F : BS (C ⊗ᵣ A ⊗ᵣ B)}
    (a : Admit p (S.tensor T) F) : Admit p T F.snd := by
  rw [BS.snd, show (assoc C A B).symm =
    (refl _).before C ≫ᵢ (assoc ..).symm by cable]
  refine peel _ S s ?_ (min_le_right ..) le_rfl a
  exact Fleet.ext fun i => mv_refl _
end Admit
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
