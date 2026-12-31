module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Take.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Blade
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.MarkBL
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.BL.BLInterval
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.CategoryTheory.Langlands.ReductionTensor

/-!
# Blades from woven shows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open Real

open MeasureTheory BLine ArithmeticIntersections.Reel FB Rates
open scoped Ac

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
variable {P : Pool} {A : Row (FB C)}

variable {v : Season Ω (system C) P} {q : Quote} {w : ℝ}

namespace Take

lemma static (r : Take Ω C P) (c : Cut A) :
    r.Pack A (fun z _ => genRed (r.height z) c) 0 := by
  apply r.exact_pack
  apply ((Jensen.SignedOn.const (coin A P.top c)).sup
    ((Jensen.SignedOn.const 0).shift r.arc.height.neg)).congr r.arc.valid.isOpen
  exact fun z hz => coin_clip A c (r.bounds hz).1.le (r.bounds hz).2

lemma sample (r : Take Ω C P) (arc : v.arc r.T r.x)
    (hw : 1 ≤ w) (hq : q.c = 0)
    {d : P.Token → Cut A} {u}
    (h : Bill v w A q 0 d r.pad u) :
    r.Pack A (fun z k => genRed (r.height z) (d k)) (q.r*q.e) := by
  have high z (hz : pt z ∈ r.T.U) : r.height z ≤ w*r.height z :=
    le_mul_of_one_le_left (r.bounds hz).1.le hw
  have booked : r.Booked A (fun z => (u (r.x z)).display)
      (fun z => q.r*(u (r.x z)).fee) :=
    fun z hz => (h.performs arc r.pass z hz).ticket (high z hz)
  refine ⟨_,_,booked.sup (r.booking (r.pos_bot A)),q.r*q.b,?_⟩
  intro z hz k hk
  have ht := (r.bounds hz).1.le
  let F := r.lift A z ⊥
  let W := 4*(w*r.height z)
  let Y := plated A r.pad P (r.height z) W (d k)
  have eq : Y ⊔ F = r.lift A z (genRed (r.height z) (d k)) := by
    unfold F Y lift plated rho
    rw [← LMS.mul_sup_left,slot_bot _ ht,coin_clip A _ ht (by unfold W; linarith only [ht,high z hz])]
    rfl
  have level : shift (r.seat A z) (-(w*r.height z)) ≤ F :=
    (shift_mono le_rfl (neg_le_neg (high z hz))).trans (r.lift_ge ht _)
  have hit : Close (w*r.height z) q.r (q.e*r.height z) (r.seat A z)
      (u (r.x z)) ⟨Y,q.b*r.height z⟩ := by
    simpa [lowered,aim,Playbill.lower,hq] using h.hit hk
  rw [← eq,Pi.sup_apply,mul_assoc]
  refine ⟨?_,?_,?_⟩
  · rw [gap_floor _ le_sup_right]
    exact (gap_anti_right (sup_le_sup le_rfl level) _).trans hit.forward
  · rw [gap_floor _ le_sup_right]
    exact (gap_anti_right (sup_le_sup le_rfl level) _).trans hit.backward
  · rw [add_zero,mul_assoc,← mul_sub,abs_mul,abs_of_pos h.toGood.pos]
    exact mul_le_mul_of_nonneg_left hit.fee h.toGood.pos.le

end Take

variable {ι : Type}

omit [LMS.CompletionTheory] in
private lemma red_sup (A Q : FB C) (s : Finset ι) (c : ι → Sb (gen C A)) (H : ℝ) :
    (s.sup (fun i => genRed H (c i))).tensor (⊤ : Sb (win H Q)) =
      s.sup (fun i => genRed H ((c i).tensor (⊤ : Sb (gen C Q)))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert,Sb.sup_tensor,ih,Finset.sup_insert]
    have e := genRed_tensor H (c i) (⊤ : Sb (gen C Q))
    rw [genRed_top] at e
    exact congrArg (· ⊔ _) e.symm

variable [Subsingleton (Eval C)]

omit [GenericKit] [LMS.CompletionTheory] [LengthComplete C] [SemTensor C] [TailTensor C] in
private lemma trivialWin {Q : FB C} (h : ¬ Active Q) {H} (hH : 0 ≤ H)
    (x : Sb (win H Q)) : x = ⊥ := by
  have := BL.subsingleton h
  exact (BL.ofSbIso hH).injective (Subtype.ext (Subsingleton.elim ..))

structure BladeQuote (q : Quote) (w m ε : ℝ) : Prop where
  billed : 0 < m
  width : 1 ≤ w
  cap : q.c = 0
  nn : 0 ≤ ε
  error : 2 * (q.r * q.e) ≤ ε * m

lemma blade [Fintype ι] [CompleteSpace Ω]
    {m ε} (s : BladeQuote q w m ε)
    (hA : A.dim = 1) {c : ι → P.Token → Cut A}
    (sample : ∀ i, Woven v w A q 0 (c i))
    {T x} (arc : v.arc T x) (pass : T.Pass) (rep : T.Repertoire)
    {Q Z : FB C} {b : (z : Ω) → Sb (win (P.H (x z)) Z)}
    (bg : ∀ h : Active Z, T.Pos (fun z => slot h.row (b z)))
    (g : Sb (gen C Z)) (f : Mor (A.obj ⊗ₒ Q) Z) :
    ∃ w, WPSHOn T.U w ∧ ∀ z, pt z ∈ T.U → ∀ k, P.admits (x z) k →
      |w z - bladeCost f (P.H (x z)) (b z) g (fun i => c i k)| ≤
        ε * P.H (x z) * Fintype.card ι * len C (win 1 Q) * m := by
  have nn z (hz : pt z ∈ T.U) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg s.nn
      (P.pos ((v.data arc).active hz)).le)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))) ((len C).nonneg (win 1 Q))) s.billed.le

  by_cases h : ¬ Active Z
  · refine ⟨_,wpshOn_const 0,fun z hz k hk => ?_⟩
    have ht := (P.pos ⟨_,hk⟩).le
    rw [bladeCost,trivialWin h ht (_ ⊔ _),Sb.rk_bot,sub_zero,abs_zero]
    exact nn z hz
  have az := not_not.mp h
  let recd (p : Pad (system C)) : Take Ω C P := ⟨T,x,v.data arc,pass,rep,p⟩
  have base p : (recd p).Pack az.row (fun z _ => b z ⊔ genRed _ g) 0 := by
    simpa using ((recd p).exact_pack (A := az.row) (b := b) (bg az)).sup ((recd p).static (A := az.row) g)
  by_cases j : ¬ Active Q
  · obtain ⟨w,hw,k⟩ := (base (.empty _)).earn
    refine ⟨w,hw,fun z hz i hi => ?_⟩
    have ht := (P.pos ⟨_,hi⟩).le
    rw [bladeCost,trivialWin j ht ⊤,Sb.tensor_bot,Mor.push_bot,sup_bot_eq]
    refine (k z hz i hi).trans ?_
    simpa using nn z hz
  have aq := not_not.mp j
  have conv : (system C).Convolution := (v.data arc).valid.conv
  have pad (i : ι) : Woven v w (A*aq.row) q 0
      (fun k => (c i k).tensor (⊤ : Sb (gen C Q))) := by
    simpa using (sample i).mul conv (Woven.unit (one_pos.trans_le s.width) aq.row)
  obtain ⟨p,hp⟩ := common_pad conv pad
  have samples := Take.Pack.finset Finset.univ (fun i =>
    (recd p).sample arc s.width s.cap (hp i).choose_spec)
  obtain ⟨u,hu,hit⟩ := (samples.withImage f (base p)).earn
  refine ⟨u,hu,fun z hz k hk => ?_⟩
  rw [bladeCost]
  have eq := red_sup A.obj Q Finset.univ (fun i => c i k) (P.H (x z))
  rw [eq]
  refine (hit z hz k hk).trans ?_
  rw [Row.dim_mul,hA,one_mul,add_zero,Finset.card_univ]
  change az.row.dim * (2 * (aq.row.dim / az.row.dim * _ * P.H (x z))) ≤
    ε * _ * _ * aq.row.dim * m
  calc
    _ = (2*(q.r*q.e)) * (Fintype.card ι * aq.row.dim * P.H (x z)) := by
      field_simp [az.row.dim_ne_zero]
    _ ≤ ε*m * (Fintype.card ι * aq.row.dim * P.H (x z)) :=
      mul_le_mul_of_nonneg_right s.error (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) aq.row.dim_pos.le) (P.pos ⟨_,hk⟩).le)
    _ = _ := by ring

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
