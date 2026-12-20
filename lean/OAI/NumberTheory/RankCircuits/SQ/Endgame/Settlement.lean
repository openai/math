/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Cashout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable [Soundness] [Tight]
variable {t : Tableau k I}

variable (s : t.Study)


theorem tether (i j) :
    s.u.Tether t.m (main i) (anchor j) (t.row j i) (t.view j) (t.ε ^ 3) :=
  ⟨t.afford j i,t.view_fits j,(t.alignment j).pool i,(s.pose j).near,by xtrop⟩

def polar (i) :=
  (((s.C i).nd (t.x i)).val ^ 2 - ((s.T i).nd (t.x i)).val ^ 2) / 2

open Sweep.Run in
theorem polar_pay (i) :
    s.polar i ≲[t.ε ^ 2] (s.chip i false).val := by
  have h : s.polar i ≤ₐ[t.m.v] (s.chip i false).val + t.r i * (2*t.ε ^ 3) :=
    prize_polar s.draw (t.link i false) (s.tether i false)
      (by rw [radius_eq]; xtrop) (s.target i).afford (s.C_afford i)
  xtrop

open Sweep.Run in
theorem stabilizer_pay (i) :
    0 ≲[t.ε ^ 2 / t.b] (s.chip i true).val + t.d i * (2*s.ρ) := by
  have h : 0 ≤ₐ[t.m.v] (s.chip i true).val + t.r i * (2*t.ε ^ 3)
            + t.r i * ((s.P i).nd (t.y i)).val :=
    prize_anchor s.draw (t.link i true) (s.tether i true)
      (by rw [radius_eq]; xtrop) (s.target i).afford (s.C_afford i)
  xtrop +cash only [h,s.main_v i]

theorem settle_card (i) :
    t.gain i (s.T i) (s.C i)
      ≲[t.ε ^ 2] s.charge i + s.bounty i + (t.vw i * t.d i) * (2*(t.b*s.ρ)) := by
  have e : t.gain i (s.T i) (s.C i) =
      s.charge i + (t.vw i * t.lam) * s.polar i := by
    unfold gain price charge polar; ring
  rw [e,bounty]
  xtrop +cash only [s.polar_pay i,s.stabilizer_pay i]

/-- Total study-score increment. -/
def invoice := ∑ i, t.gain i (s.T i) (s.C i)

theorem settlement {stop} (f : Funded k stop) :
    s.invoice + s.stash stop
      ≲[t.ε ^ 2] t.τ*t.ε ^ 2 + 2*t.J + s.winter + t.V * (2*(t.b*s.ρ)) := by
  have h : s.invoice ≲[t.ε ^ 2]
      (∑ i, s.charge i) + (∑ i, s.bounty i) + t.V * (2*(t.b*s.ρ)) := by
    unfold invoice V
    focus_sum; exact s.settle_card
  xtrop only [h,s.cashout f]

/-- Coarse unscaled invoice. -/
theorem coarse_invoice :
    s.invoice ≲[t.ε ^ 2] t.τ*t.ε ^ 2 + 2*t.J + 15*t.H*t.V := by
  xtrop +cash only [s.settlement empty_funded,s.stash_nn ∅,
    s.winter_bound,s.coarse,t.V * (2*(6*t.H))]

/-- Echo-improved unscaled invoice, paying even shipments. -/
theorem Sharp.invoice {s : t.Study} {δ L} (h : s.Sharp δ L) {stop} (f : Funded k stop) :
    s.invoice + s.stash stop
      ≲[t.ε ^ 2] t.τ*t.ε ^ 2 + (1+4*δ)*t.H*t.V + 2*t.J := by
  xtrop +cash only [s.settlement f,h.tight,h.winter_eq,t.V * (2*(2*(δ*t.H)))]

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study
