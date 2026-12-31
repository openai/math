module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Pigment.Rolling.Winding
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Name
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Losing through a true quotient -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Simulation
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] {q : Quill R C}
  {E : Ac.{0}} [Tensor E] [Abel E] [Measured E] {i : TFun C E}
  {a b : q.D} {X Y : C}

variable [Abel C] [TensorMeasured E]
  (t : Truth i q.ops) {s : q.Pigment i} (k : s.Rolling)

omit [Measured E] [TensorMeasured E] in
private theorem thread (b c : q.D) :
    t.cut (q.sign (b ⊗ₒ c)) = (i.mul ..).hom.push
      ((t.cut (q.sign b)).tensor (t.cut (q.sign c))) := by
  unfold sign
  rw [q.inc_tensor]
  exact t.both (q.sign b) (q.sign c)

private def tail (k : s.Rolling) (b c : q.D) :=
  s.L.map (b ◁ₐ q.inc c) ≫ₐ (k.turn ..).hom

omit [Abel C] in
private theorem stitch (b c : q.D) :
    tail k b c ≫ₐ s.back b ▷ₐ _ ≫ₐ spool i s.B _ _ =
      s.back (b ⊗ₒ c) := by
  rw [tail,Mor.seq_assoc]
  change _ ≫ₐ (k.turn ..).hom ≫ₐ s.wide b _ = _
  rw [k.turn_wide,s.back_nat]
  change _ ≫ₐ _ ◁ₐ i.map (aid _ ⊗ₐ aid _) = _
  erw [SemTensor.tMap_aid,i.map_aid,SemTensor.tMap_aid,Mor.seq_aid]

private def err (t : Truth i q.ops) (s : q.Pigment i) (a : q.D) :=
  dist (s.e a).range ((tRight s.B).sub (t.cut (q.sign a)))

private theorem fray (b c : q.D) :
    dist (tail k b c ≫ₐ s.back b ▷ₐ _).range
      (((⊤ : Sb s.B).tensor (t.cut (q.sign b))).tensor (t.cut (q.sign c))) ≤
    err t s (b ⊗ₒ c) := by
  have m := (spool_iso i s.B (q.P b) (q.P c)).monic
  rw [← m.pull_push ((tail _ _ _ ≫ₐ _).range), ← m.pull_push (Sb.tensor _ _)]
  refine (Mor.dist_pull_le ..).trans ?_
  rw [← Mor.range_seq,Mor.seq_assoc,stitch,
    spool,Mor.seq_push,Sb.assoc_push_tensor,Sb.push_tensor,Mor.aid_push]
  erw [← thread]
  unfold err
  rw [Pigment.back,Mor.range_seq, ← Sb.braid_push_tensor, Sb.tensor_top]
  exact Mor.dist_push_le ..

omit [Tensor E] [TensorMeasured E] in
private theorem snip {A B : E} (f : Mor A B) (U V : Sb A) (h : f.push V = ⊥) :
    rk (f.push U) ≤ dist U V := by
  have u := (abs_le.mp (abs_rk_sub_le_rdist (f.push U) (f.push V))).2
  rw [show rk (f.push V) = 0 by rw [h, Sb.rk_bot],sub_zero] at u
  exact u.trans (f.dist_push_le U V)

private theorem snipped (b c : q.D) :
    (len E).rk (tail k b c ≫ₐ s.L b ◁ₐ (t.cut (q.sign c)).proj) ≤
      err t s (b ⊗ₒ c) := by
  let V := t.cut (q.sign c)
  rw [← (len E).rk_seq_monic _ ((TensorExact.tRight_exact V.quot).map_monic (s.back_mono b))]
  change (len E).rk ((_ ≫ₐ _ ◁ₐ V.proj) ≫ₐ s.back b ▷ₐ _) ≤ _
  rw [Mor.seq_assoc,wl_seq_wr, ← wr_seq_wl (s.back b), ← Mor.seq_assoc]
  change rk ( _ ≫ₐ _ ◁ₐ V.proj).range ≤ _
  rw [Mor.range_seq]
  refine (snip _ _ _ ?_).trans (fray t k b c)
  rw [Sb.push_tensor,show V.proj.push V = ⊥ from
    (congrArg V.proj.push (Sb.ker_proj V).symm).trans V.proj.push_ker,Sb.tensor_bot]

open Reel

theorem doff (f : Mor a b) (c : q.D) :
    rk ((Can s.L f ◁ₐ (t.cut (q.sign c)).proj).push (k.reel.cut f (q.sign c))) ≤
      dist (s.e (b ⊗ₒ c)).range ((tRight s.B).sub (t.cut (q.sign (b ⊗ₒ c)))) := by
  rw [cut, send, cap, ← Mor.range_seq,Mor.seq_assoc,Mor.seq_assoc,
    wr_seq_wl, ← wl_seq_wr (s.L.map f).range.proj, ← Mor.seq_assoc,
    ← Mor.seq_assoc]
  exact ((len E).rk_seq_le_left ..).trans (snipped t k b c)

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
