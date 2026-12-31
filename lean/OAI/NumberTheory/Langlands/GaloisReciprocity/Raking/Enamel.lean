module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Raking.LowFar
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Raking.Grooves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Slot teeth in a window chamber
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Raking

open scoped Ac _root_.Topology
open _root_.Filter ArithmeticIntersections Arith

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L] [Lattice M] [BoundedOrder M] [Ranked M]

private theorem Teeth.change {l : Filter (TimeGroup G)} {w s} {K : Profile G → L}
    (h : Teeth l w s K) {K' : Profile G → M} (r : ℝ) (g : L → M)
    (hm : Monotone g) (hs : ∀ x y, g (x ⊔ y) = g x ⊔ g y) (ht : g ⊤ = ⊤) (hb : g ⊥ = ⊥)
    (hr : ∀ x, rk (g x) = rk x * r)
    (he : ∀ F, K' F = g (K F)) :
    Teeth l w (s * r) K' := by
  have hg (x) : gap ⊤ (g x) = gap ⊤ x * r := by
    simp only [gap, top_inf_eq]
    rw [← ht, hr, hr, sub_mul]
  exact {
    anti := by intro F H hf; rw [he, he]; exact hm (h.anti hf)
    width := by rw [← hb, hg, h.width, mul_right_comm]
    codim := by intro F hf; rw [he, hg, h.codim F hf, mul_right_comm]
    far := by
      intro F H hf
      simp only [he, ← hs, hg]
      simpa only [zero_mul] using (h.far F H hf).mul_const r
  }

end

open Place.Eval

section

variable [RankQuotients.{0}] {R : Arith} {v : R.Place} (q : v.Eval)
    (s : Specialization v) [s.Good] (a b : ℝ) (C D : R.Bundle)

private theorem spec_l [RedSpTensor] (X : C.Cut) :
    q.specCut s a b (C.tensor D) (X.tensor ⊤) =
      (q.chamberTensor a b).cyl D (q.specCut s a b C X) := by
  rw [Sb.tensor_top]
  have h := q.atSp_cyl s a b D (A := C) X
  erw [genTensor_cyl] at h
  exact h

private theorem spec_r [RedSpTensor] [EvalRank] (Y : D.Cut) :
    q.specCut s a b (C.tensor D) (Sb.tensor ⊤ Y) =
      (q.chamberTensor a b).lcyl C (q.specCut s a b D Y) := by
  have hy : Sb.tensor (X := C.gen) ⊤ Y = R.genTensor.lcyl C (Y := D) Y := by
    erw [Sb.top_tensor, genTensor_lcyl]; rfl
  erw [hy, TensorPP.lcyl, TensorPP.lcyl, specCut, specCut, ← q.atSp_cyl]
  exact (q.obs s a b).sp_map_iso ..

set_option backward.isDefEq.respectTransparency.types false in
theorem spec_cross (X : C.Cut) (Y : D.Cut) :
    q.specCut s a b (C.tensor D) (X.tensor ⊤ ⊔ Sb.tensor ⊤ Y) =
      q.specCut s a b (C.tensor D) (X.tensor ⊤) ⊔
      q.specCut s a b (C.tensor D) (Sb.tensor ⊤ Y) := by
  unfold specCut Place.Eval.atSp
  rw [← RawPP.Hom.app_sup]
  exact congrArg ((q.Q a b).app) (s.sp_cross a b C D X Y)

set_option backward.isDefEq.respectTransparency.types false in
private theorem spec_cross_codim [EvalRank] (X : C.Cut) (Y : D.Cut) :
    gap ⊤ (q.specCut s a b (C.tensor D) (X.tensor ⊤) ⊔
        q.specCut s a b (C.tensor D) (Sb.tensor ⊤ Y)) =
      width a b * (C.rank - rk X) * (D.rank - rk Y) := by
  have h := rk_sup_add_rk_inf (X.tensor (⊤ : D.Cut)) (Sb.tensor ⊤ Y)
  rw [Sb.rk_tensor, Sb.rk_tensor, Sb.rk_top, Sb.rk_top] at h
  have he : X.tensor ⊤ ⊓ Sb.tensor ⊤ Y = X.tensor Y := by
    rw [Sb.tensor_top, Sb.top_tensor, Sb.tensor_eq_inf]
  rw [he, Sb.rk_tensor] at h
  have hr : (C.tensor D).rank = C.rank * D.rank := R.rank_tensor ..
  rw [← spec_cross, q.codim_specCut, hr]
  rw [show rk _ = rk X * D.rank + C.rank * rk Y - rk X * rk Y from
    eq_sub_of_add_eq h]
  ring

end

open FundamentalCurve

variable [LevelSourceAPI] [HaveContact] [RankQuotients.{0}] [ChamberGrade] [EvalRank]
    [RedSpTensor] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    (A : T.Atlas) [A.Valid] [A.Unit]
    {v : Option Nat.Primes} [(B.compact v).canSpec.Good]
    (q : (B.compact v).Eval) (a b : ℝ)
    {d e : ℝ}

local notation "S" => q.specCut (Place.canSpec (B.compact v)) a b

set_option backward.isDefEq.respectTransparency.types false in
theorem enamel (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∃ l : Filter (TimeGroup T.K), l.NeBot ∧ Tines l d e (width a b)
      (fun F => S ((A.tape.T d).tensor (A.tape.T e)) ((A.label.kernel d F).tensor ⊤))
      (fun F => S ((A.tape.T d).tensor (A.tape.T e)) (Sb.tensor ⊤ (A.label.kernel e F))) := by
  let L : T.Level := .full
  have hx := (L.compactPt v q).high_contact
  have hl := low_neBot hx
  let l : Filter (TimeGroup T.K) := low (TimeGroup.stab L.K (L.compactPt v q))
  refine ⟨l, hl, ?_⟩

  have cost {w} (hw : 0 ≤ w) (F : Profile T.K) (hf : F.mass ≤ w) :
      (A.tape.T w).rank - rk (A.label.kernel w F) = F.mass := by
    rw [rank_tape hw, rank_slot hw, max_eq_left (sub_nonneg.mpr hf), sub_sub_cancel]
  have teeth {w} (hw : 0 ≤ w) :
      Teeth l w (width a b) (fun F => S (A.tape.T w) (A.label.kernel w F)) := by
    constructor
    · exact (q.specCut_mono ..).comp_antitone (A.isTape.source_good.ker_antitone hw)
    · rw [gap, top_inf_eq, RankPP.rk_bot, sub_zero, RankPP.rk_eq,
        chamber_top]
      exact congrArg (width a b * ·) (rank_tape (A := A) hw)
    · intro F hf
      rw [codim_specCut, cost hw F hf]
    · intro F J h
      have hh := low_overlap hx J F (L.overlapLaw A.isTape v q)
        (w := w) (by rwa [add_comm]) (t := width a b)
        (le_max_right ..) (fun _ => overlap_nonneg ..)
      refine hh.congr fun z => ?_
      rw [Place.Eval.tapeOverlap, overlap_width, sup_comm]

  let C := A.tape.T d
  let D := A.tape.T e
  let t := q.chamberTensor a b
  constructor
  · refine (teeth hd).change e (t.cyl D) (t.cyl_mono _) (t.cyl_sup _) (t.cyl_top ..)
      (t.cyl_bot ..) ?_ (fun _ => spec_l ..)
    intro x
    have hr : rk (t.cyl D x) = rk x * D.rank := q.chamber_len_cyl ..
    simpa only [D, rank_tape he] using hr
  · refine (teeth he).change d (t.lcyl C) (t.lcyl_mono _) (t.lcyl_sup _) (t.lcyl_top ..)
      (t.lcyl_bot ..) ?_ (fun _ => spec_r ..)
    intro x
    rw [TensorPP.lcyl, RankPP.rk_map_hom]
    have hr : rk (t.cyl C x) = rk x * C.rank := q.chamber_len_cyl ..
    simpa only [C, rank_tape hd] using hr
  · intro F J hf hj
    rw [spec_cross_codim, cost hd F hf, cost he J hj]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Raking
