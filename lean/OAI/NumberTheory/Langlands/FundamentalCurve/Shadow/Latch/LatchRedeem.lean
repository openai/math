module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.Ticket.LatchTicket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchToken
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungPointCell

/-! # Redeeming tickets for tokens and back -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

open Rung Dial Tower.Level

variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.wires.Laws] [Stations L] [Normal L] [L.CompactLaws] [SlopeKit B.R]
variable {a b : L.CompactPt → ℝ}

private theorem bounds_iff {X : B.R.NG} {e : IsoA X X}
    (hx : (W L X).rank = 1)
    {f} (hf : (W L X).Strict (W L X) f) (fe : L.liftArrow f = e.hom)
    (hb : ∀ x, 0 ≤ b x) :
    Bounds (s L) a b e.hom e.inv ↔ Band L 1 (fee (W L X) (W L X) f) a b := by
  let D := fee (W L X) (W L X) f
  have g : (s L).Strict e.hom := fe ▸ (strict_lift L).mpr hf
  have inv : (s L).Inverse (s L) e.hom e.inv := L.wires.inverse e
  have r : (s L).rank e.hom = 1 :=
    (iso_src L e).trans ((wire_space L X).symm.trans hx)
  have q (p : L.Pt) (t) : (s L).q p t e.hom = 1 - speed p t D := by
    rw [← fe, obs_q L p hf.rat,Bundle.obsRank,speed_bundle,hx]
  have low (x : L.CompactPt) :
      a x ≤ (s L).depth x.pt e.hom ↔ ∀ t, 0 ≤ t → t < a x → x.slope D t = 1 := by
    rcases le_or_gt (a x) 0 with ha|ha
    · exact iff_of_true ((EReal.coe_nonpos.mpr ha).trans (g.strictAt _).ok)
        (fun _ ht lt => ((ha.trans ht).not_gt lt).elim)
    · have le : x.slope D 0 ≤ 1 :=
        (less x (fee_fromOn ..) _).trans_eq hx
      rw [low_speed x ha le,← (s L).q_zero_iff (g.strictAt _) ha,q,sub_eq_zero]
      exact eq_comm
  have high (x : L.CompactPt) :
      -↑(b x) ≤ (s L).depth x.pt e.inv ↔ ∀ t, 0 ≤ t → b x ≤ t → x.slope D t = 0 := by
    rw [high_speed x (hb x),inv.pole (g.strictAt _) (hb x)]
    simp only [q,r,sub_sub_cancel]
    exact Iff.rfl
  have off (p : L.Pt) : 0 ≤ (s L).depth p e.inv ↔ p.toPoint D = 0 := by
    have eq := inv.strictAt (g.strictAt p)
    rw [r,q,speed_neg _ le_rfl] at eq
    have h : (s L).StrictAt p e.inv ↔ 0 ≤ (s L).depth p e.inv :=
      ⟨fun h => h.ok, fun h => ⟨inv.rat g.rat,h⟩⟩
    rw [← h,eq]
    simp
  exact ⟨fun h => ⟨fun x t => (low x).mp (h.low x) t, fun x t => (high x).mp (h.high x) t,
                   fun p k => (off p).mp (h.wander p ((wandering_iff p).mpr k))⟩,
         fun h => ⟨g, fun x => (low x).mpr (fun _ => h.lower x),
           fun x => (high x).mpr (fun _ => h.upper x),
           fun p k => (off p).mpr (h.wander p ((wandering_iff p).mp k))⟩⟩

public theorem token_iff (hb : ∀ x, 0 ≤ b x) :
    Token L.wires a b ↔ ∃ X, Ticket a b (L.wire X) (L.wire X) := by
  constructor
  · rintro ⟨X,m,e,g⟩
    obtain ⟨u,_,eq,_⟩ := lifts_iso (L := L) (e := e) g.strict.rat
    have hf := (strict_lift L).mp (eq.symm ▸ g.strict)
    have hx := (wire_space L X).trans m
    exact ⟨X,hx,_,hf,u.hom_isIso,(bounds_iff hx hf eq hb).mp g⟩
  · rintro ⟨X,hx,f,hf,i,k⟩
    obtain ⟨v,fv,vf⟩ := i
    let e : IsoA X X := ⟨L.liftArrow f, L.liftArrow v,
      by rw [← L.liftArrow_seq,fv,L.liftArrow_aid],
      by rw [← L.liftArrow_seq,vf,L.liftArrow_aid]⟩
    exact ⟨X,(wire_space L X).symm.trans hx,e,(bounds_iff hx hf rfl hb).mpr k⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

