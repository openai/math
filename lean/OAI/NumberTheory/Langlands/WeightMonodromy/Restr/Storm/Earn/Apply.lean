module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.Ticket
public import OAI.NumberTheory.Langlands.Space
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Site
import OAI.NumberTheory.Langlands.AR.Boxes.BoxesPrice
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Applying capacity

For (i) we bound a whole reading space, not just the joint image for a given list;
(ii) uses exact packet rank by interpolation at the anchor.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
open Thick Packet AR AR.Boxes

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D} {C : Chart A} {L : Panel.Law Ω}
  {M : Ledger A} {c : ℝ} {t : Test K}
  {ν : Digits}

@[expose]
public def Test.cap (t : Test K) (c : ℝ) :=
  K.d * (t.W * cost t.w t.J + t.d * mass t.w t.J + t.error c)

private def full (t : Test K) (C : Chart A) (ν : Digits) (a b : r.V → ℝ) :
    Boxes.Stack Subtype.val A.ar (C.row ν) a b :=
  fun v => A.ar.sp v.val (t.packet C ν) (a v) (b v)

variable (ht : t.OK) (hA : A.Good L) (hC : C.Law)
  (hM : Sections M) (hν : FitsCut D ν)
  (hw : t.w * logPrime r.anchor ≤ D)

include ht hC hM hν hw in
private theorem covers {a b : r.V → ℝ} {μ} (hμ : FitsCut D μ) (hle : μ ≤ ν)
    (v : r.V) {u w' J'} (hu : u ≤ b v) (hw' : w' ≤ t.w) (hJ' : J' ≤ t.J) :
    reading C M μ ν v a u w' J' ≤ M.span (full t C ν a b) := by
  have hp : (A.ar.gen.map (C.proj μ ν)).push (C.mark μ (J'.profile w')) ≤ t.packet C ν := by
    have le := Band.profile_mono hJ' hw'
    have had := admit_mask ht.order.le hw t.J
    rw [hC.proj_mark hμ hν hle, Test.packet, ← sup_eq_right, ← hC.join hν (had.mono le) had,
      sup_eq_right.mpr le]
  unfold reading
  refine Finset.le_sup_of_le (Finset.mem_univ v) ?_
  rw [← hM.ch _ _ le_rfl hu le_rfl, Mor.seq_push, ← (hM.scales v).exact.sub_push]
  refine Mor.push_mono _ (AF.sub_mono _ ?_)
  exact (Mor.push_mono _ (A.ar.sp_natural _ _ hp _ _)).trans
    ((A.ar.sp_strict _ _).isSub le_rfl hu)

include ht hM in
private theorem small (ticket : Ticket C ν t.d t.T t.w t.J (t.cap c))
    {a b : r.V → ℝ} (hab : a ≤ b)
    (hd : Boxes.degree (weights P) Subtype.val a = t.d)
    (hT : dot (weights P) Subtype.val (b - a) = t.T) :
    rk (M.span (full t C ν a b)) ≤ t.cap c := by
  obtain ⟨U, hU⟩ := ticket
  have hp := hM.minimum (full t C ν a b) (hd.trans_ge ht.degree) hab
  refine EReal.coe_le_coe_iff.mp ((hp.2 (Set.mem_range_self U)).trans (le_trans ?_ hU))
  rw [score, hd, ← hT, ← dot_mul]
  refine add_le_add le_rfl (EReal.coe_le_coe (add_le_add le_rfl (dot_mono (R := A.ar) ?_)))
  intro v
  have h := A.ar.gap_sp v.val (t.packet C ν) U (a v) (b v)
  rw [max_eq_left (sub_nonneg.mpr (hab v))] at h
  exact h

include ht hA hC hν hw in
private theorem rank [OrbitLaw] (h : t.w * logPrime r.anchor ≤ rest D ν) :
    rk (t.packet C ν) = K.d * mass t.w t.J := by
  have hs := hA.law
  have hj : t.J.span ≤ logPrime r.anchor := by
    rw [← hs.star_L]
    refine ht.narrow.short.trans ((Real.log_le_sub_one_of_pos (by norm_num)).trans
      ((show (5:ℝ)/4-1 ≤ 1/2 by norm_num).trans s.phase_valid.L_bound))
  obtain ⟨_, _, _, hm⟩ := hs.partner ht.order.le hj h
  have e := (hC.ramp hν (admit_mask ht.order.le hw t.J) _ ((hm.mono hs le_sup_left).cost hs)).rk_eq
    (Set.right_mem_Icc.mpr zero_le_one)
  rw [Chart.stroke, StepProfile.scale_one, Band.mass_profile, max_eq_left ht.order.le, mul_one] at e
  have hn : (K.d : ℝ) ≠ 0 := by rw [← K.card_G]; exact_mod_cast Nat.card_pos.ne'
  rw [Test.packet, e, mass, K.card_G, mul_left_comm (K.d : ℝ), mul_div_cancel₀ _ hn]

include ht hA hC hM hw in
public theorem earned_of_ticket [OrbitLaw]
    (ticket : ∀ ν, FitsCut D ν → rest D ν = t.W →
      Ticket C ν t.d t.T t.w t.J (t.cap c)) :
    Earned c C M t where
  listed := hw
  joint {ν} hfit hW {a b} hab hd hT := by
    refine ⟨_, small ht hM (ticket _ hfit hW) hab hd hT, ?_⟩
    intro μ hμ hle v u w' J' hu _ hw' hJ'
    exact covers ht hC hM hfit hw hμ hle v hu hw' hJ'
  price {ν} hfit hW h _ := by
    obtain ⟨U, hU⟩ := ticket _ hfit hW
    have hr := rank ht hA hC hfit hw (h.trans hW.ge)
    have id : t.d * gap U (t.packet C ν) + (t.T-t.d) * gap (t.packet C ν) U =
        t.d * rk U + t.T * gap (t.packet C ν) U + -(t.d * rk (t.packet C ν)) := by
      rw [gap, gap, inf_comm]; ring
    refine ⟨U, ?_⟩
    rw [id, hr, EReal.coe_add, ← add_assoc]
    refine (add_le_add hU le_rfl).trans ?_
    rw [← EReal.coe_add, Test.cap]
    exact EReal.coe_le_coe (le_of_eq (by ring))

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
