module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mesh
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ChamberFace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowMixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.Sb.Wall

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.RankPP.Transport

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mesh

theorem Tight.congr {s M f g H} (h : Tight s M f H) (hs : 0 ≤ s)
    (e : ∀ x ≤ s, g x = f x) : Tight s M g H := by
  refine ⟨(e _ hs).trans h.1, fun n hn => ?_⟩
  have : energy s n g = energy s n f := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    have a y (hy : y ≤ (n : ℝ)) : y * step s n ≤ s :=
      (mul_le_mul_of_nonneg_right hy (div_nonneg hs (by positivity))).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    rw [rise, rise, e _ (a _ hi'), e _ (a _ (by linarith))]
  rw [this]; exact h.2 n hn

end OAI.NumberTheory.Langlands.FundamentalCurve.Mesh

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
open FundamentalCurve
open scoped Ac

variable [RankQuotients.{0}] {R : Arith} {v : R.Place} (e : v.Eval) {A : R.B}

private theorem face_wall (U : Sb A.obj) (a b : ℝ) :
    (e.chamberTensor a b).cyl A (e.face a b U) ⊔
      (e.chamberTensor a b).lcyl A (e.face a b U) =
    e.face a b (A := A ⊗ₒ A) (U.wall U) := by
  rw [face, face, ← Q_cyl, ← (e.chamberTensor_compat a b).lcyl, ← RawPP.Hom.app_sup]
  refine congrArg ((e.Q a b).app (X := A ⊗ₒ A)) ?_
  apply Eq.trans _ ((v.reduce_rightExact a b).sub_sup _ _).symm
  refine congrArg₂ (· ⊔ ·) ?_ ?_
  · exact (v.lft_image a b A A U).trans (congrArg _ (U.tensor_top _))
  · exact (v.rgt_eq a b A A _).symm.trans
      ((v.rgt_image a b A A U).trans (congrArg _ (U.top_tensor _)))

variable [SlopeTensor R]

private theorem gap_face (a b : ℝ) (U : Sb A.obj) :
    Langlands.gap ⊤ (e.face a b U) = e.trace U.quot (b-a) := by
  rw [Langlands.gap, top_inf_eq]
  have top : Ranked.rk (⊤ : (e.chamber a b).pred A) = A.rank * width a b :=
    (e.chamber_top ..).trans (mul_comm ..)
  exact (congrArg₂ (· - ·) top (e.len_face ..)).trans (sub_sub_cancel ..)

private theorem gap_face_mark (a b : ℝ) (U : Sb A.obj) (t : ℝ) :
    Langlands.gap ⊤ (e.face a b U ⊔ e.mark a b t A) = e.trace U.quot (min t (b-a)) := by
  rw [Langlands.gap, top_inf_eq]
  have top : Ranked.rk (⊤ : (e.chamber a b).pred A) = A.rank * width a b :=
    (e.chamber_top ..).trans (mul_comm ..)
  exact (congrArg₂ (· - ·) top (e.len_face_sup_mark ..)).trans (sub_sub_cancel ..)

omit [RankQuotients.{0}] in
private theorem trace_env (X : R.C) : Mesh.Envelope (e.trace X) (e.slope X) := by
  intro x y hx hxy
  rw [mul_comm, mul_comm (y-x)]
  exact e.trace_sub_bounds _ hx hxy

omit [RankQuotients.{0}] in
private theorem tight_quot {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (U : Sb A.obj) :
    Mesh.Tight s A.rank (fun t => e.trace U.quot (m*t) / m)
      (e.trace (U.quot ⊗ₒ U.quot) (m*s) / m) := by
  have zero X : e.trace X (m*0) / m = 0 := by rw [mul_zero, e.trace_of_nonpos X le_rfl, zero_div]
  refine Mesh.tight_of_envelope hs (fun t => e.trace (U.quot ⊗ₒ U.quot) (m*t) / m) _
    ?_ (fun x => e.slope_nonneg ..) (zero _) (zero _) (Mesh.Envelope.resize (e.trace_env U.quot) hm) ?_
  · exact (e.slope_le_of_epic U.proj_epic _).trans_eq (e.slope_bundle A _)
  · intro x y hx hy
    simpa only [e.slope_tensor, sq] using Mesh.Envelope.resize (e.trace_env (U.quot ⊗ₒ U.quot)) hm hx hy

private theorem chamber_mesh {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m)
    (x : (e.chamber (-(m*s)) 0).pred A) :
    Mesh.Tight s A.rank (fun t => Langlands.gap ⊤ (x ⊔ e.mark (-(m*s)) 0 (m*t) A) / m)
      (Langlands.gap ⊤ ((e.chamberTensor (-(m*s)) 0).cyl A x ⊔
        (e.chamberTensor (-(m*s)) 0).lcyl A x) / m) := by
  obtain ⟨U,h⟩ := (e.faceScene ..).surj x
  rw [← h, faceScene_val, e.face_wall, gap_face, zero_sub, neg_neg, e.trace_iso (U.wallQuot U)]
  refine (e.tight_quot hs hm (A := A) U).congr hs fun t ht => ?_
  rw [gap_face_mark, zero_sub, neg_neg,
    min_eq_left (mul_le_mul_of_nonneg_left ht hm.le)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}

@[expose] def SquareTest (r : ℝ → WinRead S) : Prop :=
  ∀ {s m : ℝ} (_ : 0 ≤ s) (_ : 0 < m) {X} (x : (r (m*s)).pred X),
    let p := r (m*s)
    Mesh.Tight s (S.mass X)
      (fun t => gap ⊤ (x ⊔ p.mark (m*t) X) / m)
      (gap ⊤ (p.ten.cyl X x ⊔ p.ten.lcyl X x) / m)

private theorem pull_gap {D : Ac} [Tensor D] {P : RankPP D ℝ}
    (ten : TensorPP P.toRawPP) (F : TFun C D) (x : (P.pull F.toAF).pred X) :
    gap (⊤ : (P.pull F.toAF).pred _) ((ten.pull F).cyl X x ⊔ (ten.pull F).lcyl X x) =
      gap ⊤ (ten.cyl (F X) x ⊔ ten.lcyl (F X) x) := by
  rw [TensorPP.pull_cyl, TensorPP.pull_lcyl]
  change gap (⊤ : P.pred _) (_ ⊔ _) = _
  rw [← P.map_sup, ← P.gap_map_hom (F.mul X X) ⊤ (_ ⊔ _), P.map_hom_top]

variable [RankQuotients.{0}] {R : Arith} [SlopeTensor R] {v : R.Place}

theorem chamber_square (e : v.Eval) (σ : Specialization v)
    {F : TFun C R.B} (j : S.Emb (R.wireOver F)) :
    SquareTest (chamber e σ j) := by
  intro s m hs hm X x
  let ten := e.chamberTensor (-(m*s)) 0
  change Mesh.Tight _ _ _ (gap (⊤ : ((e.chamber _ _).pull F.toAF).pred _)
    ((ten.pull F).cyl X x ⊔ (ten.pull F).lcyl X x) / m)
  rw [pull_gap, ← rank_map_wire j]
  exact e.chamber_mesh hs hm x

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
