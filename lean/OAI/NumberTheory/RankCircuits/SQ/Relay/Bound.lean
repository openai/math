/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Relay.Family

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

variable {z : Station} (k : Setup z) {s : Slot}
variable [Soundness]


variable {m : Scale} (le : m ≤ k.f) (ok : s.Good m)

section
include le ok

theorem body_volume_mod : m.Mod (k.body s 0).vol := by
  have h : s.Good k.f := by xtrop only [le,ok]
  xrtrop only [le,ok,k.body_vol_lower h k.f.mod_zero,k.body_vol_upper h k.f.mod_zero]

theorem body_positive (U) : m.Mod (max ((k.body s 0).d U).val 0) := by
  have h : s.Good k.f := by xtrop only [le,ok]
  xrtrop only [le,ok,k.body_upper h k.f.mod_zero U]

theorem degree_positive {Y : (z.X s).Flag} (y : Y.Fits m) :
    m.Mod (max ((k.body s 0).dg Y).val 0) := by
  have h : s.Good k.f := by xtrop only [le,ok]
  obtain ⟨b,n,p,box⟩ := y.bound
  have e := (k.body s 0).dg_window_upper
    (by xtrop only [le]) p.neg p box (by cash only [n])
    (c := z.G.res (k.tax s)) (k := k.roof.fast)
    (fun x _ _ => by xrtrop +cash only [le,ok,k.body_upper h k.f.mod_zero (Y.cut x)])
  have tax : m.Mod (k.tax s) := by xtrop only [ok]
  xrtrop +cash only [le,tax,p,e,k.body_volume_mod le ok]

theorem energy_lower {Y : (z.X s).Flag} (y : Y.Fits m) :
    m.Mod (min (k.energy s Y).val 0) := by
  unfold energy; xrtrop only [le,ok,k.degree_positive le ok y]

end

omit [Soundness] in
theorem energy_degree (ok : s.Good k.f) (Y : (z.X s).Flag) :
    s.mu * (k.energy s Y).val =ₐ[z.G.v] -((k.body s 0).dg Y).val := by
  unfold energy; xrtrop +cash only [ok]

omit [Soundness] in
theorem horiz_degree (ok : s.Good k.f) (Y : (z.X s).Flag) :
    s.nu * (k.hEnergy s Y).val =ₐ[z.G.v] -((k.body s 0).dg Y).val := by
  unfold hEnergy; xrtrop +cash only [ok]

namespace Sweep

variable {k} {I : Deck} (q : k.Sweep I) (i : I)

omit [Soundness] in
/-- Round arbitrary input to grid without worsening either energy. -/
theorem round {Y : q.Card i} (b : Y.box (q.wall i)) :
    ∃ T : q.Card i, T.On (q.face i).grid ∧ T.Nudged Y q.η ∧
      k.energy (q.s i) T ≤ k.energy (q.s i) Y ∧
      k.hEnergy (q.s i) T ≤ k.hEnergy (q.s i) Y := by
  let f := fun U => (k.body (q.s i) 0).d U
  obtain ⟨p,e⟩ := (q.face i).grid.exists_pick_cut Y (fun U => -f U)
  have y : Y.Within (q.face i).grid.lo (q.face i).grid.hi := by
    rw [(q.face i).lo,(q.face i).hi]; exact b
  have step := y.round_bounds p
    ⟨q.fine.1.le,fun _ => ((q.face i).width _).le⟩ (by xtrop only [q.fine])
  have l := y.round_lift_le p (fun U => -f U) e
  rw [Flag.lift_neg (h:=f),Flag.lift_neg (h:=f)] at l
  refine ⟨_,Flag.round_on Y p,Flag.Nudged.of_bracket step.1 step.2, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right l (by xrtrop only [q.good i])
  · exact div_le_div_of_nonneg_right l (by xrtrop only [q.good i])

theorem paid_face {Y : q.Card i} (b : Y.On (q.face i).grid)
    (m : k.f.Mod ((k.body (q.s i) 0).dg Y)) : k.PaidFlag (q.s i) Y := by
  refine k.paidFlag_of_on (q.good_f i) ?_ ?_ ?_ b m
  · rw [(q.face i).lo]; xtrop only [q.wall_ok i]
  · rw [(q.face i).hi]; xtrop only [q.wall_ok i]
  · intro; rw [(q.face i).width]; exact q.fine.2.2
end Sweep

end OAI.NumberTheory.RankCircuits.SQ.Setup
